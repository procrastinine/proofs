module

public import Quench.Three.Characters.CentralRelations

/-!
# The polynomial identity on a space of functions

Only commutation with the two generators is required. Passing to
the centralizer of the cube makes this cube a scalar over a
commutative ring. The conclusion is a succession of first-order
differences in its square.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.FourPhase.Central

open Polynomial

variable {K R A : Type*} [Field K] [Ring A] [Algebra K A]
  {Q : Phases K} {i j k l : Index} {Z S T : A}

def roots (Q : Phases K) (i j k l : Index) : List K :=
  [1,-1,(Q.z j)⁻¹ ^ 2,(Q.z k)⁻¹ ^ 2,(Q.z l)⁻¹ ^ 2,
    -(Q.z i*Q.z j)^3,-(Q.z i*Q.z k)^3,-(Q.z i*Q.z l)^3,Q.z i^6]

def steps (Z : A) (bs : List K) (y : A) : A :=
  bs.foldr (fun b x => Z^2*x - b • x) y

theorem steps_cons (b : K) (bs : List K) (y : A) :
    steps Z (b :: bs) y = Z^2*steps Z bs y - b • steps Z bs y := rfl

theorem map_steps {D : Type*} [Ring D] [Algebra K D] (f : A →ₐ[K] D) (y : A) (bs : List K) :
    f (steps Z bs y) = steps (f Z) bs (f y) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [steps_cons,steps_cons,map_sub,map_mul,map_pow,map_smul,ih]

section Scalar

variable [CommRing R] [Algebra K R] [Algebra R A] [IsScalarTower K R A] (u : R)

theorem scalar_steps (bs : List K) (y : A) :
    steps (u • (1:A)) bs y =
      (bs.map (fun b => u^2-algebraMap K R b)).prod • y := by
  induction bs with
  | nil => simp [steps]
  | cons b bs ih =>
    rw [steps_cons,ih,List.map_cons,List.prod_cons,mul_smul,sub_smul,
      IsScalarTower.algebraMap_smul,sq,sq,smul_mul_assoc,mul_smul_comm,one_mul,
      ← smul_smul,smul_mul_assoc,smul_mul_assoc,one_mul]
    congr 1
    module

theorem kill_eq (Q : Phases K) (h : Four i j k l) :
    kill Q u i = ((roots Q i j k l).map (fun b => u^2-algebraMap K R b)).prod := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  have he : (univ : Finset Index).erase i = {j,k,l} := by
    have hu : ({i,j,k,l} : Finset Index) = univ := by
      apply eq_univ_of_card
      simp [h₁,h₂,h₃,h₄,h₅,h₆,Index]
    rw [← hu,erase_insert (by simp [h₁,h₂,h₃])]
  rw [kill,eraseOther,eraseThird,he]
  simp only [roots,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,map_one,map_neg,
    prod_insert (show j ∉ ({k,l}:Finset Index) by simp [h₄,h₅]),
    prod_insert (show k ∉ ({l}:Finset Index) by simp [h₆]),prod_singleton]
  ring

theorem Relations.difference [Infinite K] (h : Relations Q u S T) (hq : Four i j k l) :
    steps (u • (1:A)) (roots Q i j k l) (Q.projector T i) = 0 := by
  rw [scalar_steps,← kill_eq u Q hq]
  exact h.annihilate i

end Scalar

abbrev algebraCenter (K A : Type*) [Field K] [Ring A] [Algebra K A] :
    Algebra (Subalgebra.center K A) A :=
  Algebra.ofModule (fun _ _ _ => smul_mul_assoc _ _ _) fun x a b => by
    change a * (x.val * b) = x.val * (a*b)
    rw [← mul_assoc,← mul_assoc,Subalgebra.mem_center_iff.mp x.property a]

theorem translation [Infinite K] (hs : S^2 = 1) (ht : aeval T Q.polynomial = 0)
    (hz : (S*T)^3 = Z) (h₁ : Z*S = S*Z) (h₂ : Z*T = T*Z) (hq : Four i j k l) :
    steps Z (roots Q i j k l) (Q.projector T i) = 0 := by
  let B := Subalgebra.centralizer K ({Z} : Set A)
  have hb (x : A) (hx : Z*x=x*Z) : x ∈ B := by
    rw [show B = _ from rfl,Subalgebra.mem_centralizer_iff]
    rintro g hg
    rw [Set.mem_singleton_iff.mp hg]
    exact hx
  let s : B := ⟨S,hb S h₁⟩
  let t : B := ⟨T,hb T h₂⟩
  let u : Subalgebra.center K B := ⟨⟨Z,hb Z rfl⟩,by
    rw [Subalgebra.mem_center_iff]
    intro a
    exact Subtype.ext (Subalgebra.mem_centralizer_iff K |>.mp a.property Z
      (Set.mem_singleton _)).symm⟩
  let := algebraCenter K B
  have h : Relations Q u s t := by
    refine ⟨Subtype.ext hs,?_,?_⟩
    · rw [Subalgebra.smul_def,smul_eq_mul,mul_one]
      exact Subtype.ext hz
    apply Subtype.ext
    change B.val (aeval t Q.polynomial) = B.val 0
    rw [← aeval_algHom_apply,map_zero]
    exact ht
  have he := congrArg B.val (h.difference u hq)
  rw [map_steps,map_zero,Subalgebra.smul_def,smul_eq_mul,mul_one,
    Phases.projector,← aeval_algHom_apply] at he
  exact he

end Quench.Potts.FourPhase.Central
