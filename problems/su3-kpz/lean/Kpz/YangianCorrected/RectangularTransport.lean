import Kpz.YangianCorrected.StepNaturality
import Kpz.YangianCorrected.CoefficientMap

/-!
# Register matrices under maps between windows

A linear map between two windows that commutes with the spins and with the
level-one vectors also commutes with the register matrices, for every number
of terms that is kept in the product.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalVertex
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.Yangian.Corrected
open Fundamental Symmetric Axis
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Fundamental
section Pair
variable {A B P : Type*} [Ring A] [Ring B] [Ring P] [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ P]

theorem map_lag (φ : P →ₐ[ℂ] A) (M : ℕ → Block P) (k : ℕ) :
    φ.mapMatrix (lag M k) = lag (φ.mapMatrix ∘ M) k := by
  cases k <;> simp [lag]

/-- A series solves the equations if its images under two maps that separate points do. -/
theorem Solution.of_images (φ : P →ₐ[ℂ] A) (ψ : P →ₐ[ℂ] B) (h : ∀ x, φ x = 0 → ψ x = 0 → x = 0)
    {q j : Triple P} {M : ℕ → Block P} (h₁ : Solution (φ ∘ q) (φ ∘ j) (φ.mapMatrix ∘ M))
    (h₂ : Solution (ψ ∘ q) (ψ ∘ j) (ψ.mapMatrix ∘ M)) : Solution q j M := by
  have hs {X Y : Block P} (h₁ : φ.mapMatrix X = φ.mapMatrix Y) (h₂ : ψ.mapMatrix X = ψ.mapMatrix Y) :
      X = Y := by
    ext a b
    refine sub_eq_zero.mp (h _ ?_ ?_)
    · rw [map_sub]
      exact sub_eq_zero.mpr (congrFun (congrFun h₁ a) b)
    · rw [map_sub]
      exact sub_eq_zero.mpr (congrFun (congrFun h₂ a) b)
  refine ⟨⟨hs ?_ ?_,fun n i => hs ?_ ?_,fun n => funext fun i => hs ?_ ?_⟩,fun n => hs ?_ ?_⟩
  · rw [map_one]
    exact h₁.base
  · rw [map_one]
    exact h₂.base
  · simpa only [Ring.lie_def,map_sub,map_mul,total,Pi.add_apply,map_add,map_T,map_lift,
      map_zero,Function.comp_apply] using h₁.invariant n i
  · simpa only [Ring.lie_def,map_sub,map_mul,total,Pi.add_apply,map_add,map_T,map_lift,
      map_zero,Function.comp_apply] using h₂.invariant n i
  · have he := congrFun (h₁.intertwines n) i
    simpa only [error,solved,applyPair,Pi.add_apply,Pi.zero_apply,plus,minus,Pi.sub_apply,
      map_sub,map_add,map_mul,map_T,map_lift,map_twist,map_lag,map_zero,Function.comp_apply] using he
  · have he := congrFun (h₂.intertwines n) i
    simpa only [error,solved,applyPair,Pi.add_apply,Pi.zero_apply,plus,minus,Pi.sub_apply,
      map_sub,map_add,map_mul,map_T,map_lift,map_twist,map_lag,map_zero,Function.comp_apply] using he
  · rw [map_det,h₁.normalized]
    cases n <;> simp [delta]
  · rw [map_det,h₂.normalized]
    cases n <;> simp [delta]

end Pair

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Two operators side by side. -/
def beside (α β : Type) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] :
    Mat α × Mat β →ₐ[ℂ] Mat (α ⊕ β) where
  toFun X := fromBlocks X.1 0 0 X.2
  map_one' := fromBlocks_one
  map_mul' X Y := by simp [fromBlocks_multiply]
  map_zero' := fromBlocks_zero
  map_add' X Y := by simp [fromBlocks_add]
  commutes' z := by
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
    change fromBlocks (z•(1 : Mat α)) 0 0 (z•(1 : Mat β)) = _
    rw [← fromBlocks_one,fromBlocks_smul,smul_zero,smul_zero]

variable {q j : Triple (Mat α)} {p l : Triple (Mat β)} {M : ℕ → Block (Mat α)} {N : ℕ → Block (Mat β)}

/-- The doublet series commute with every map that commutes with the generators. -/
theorem Solution.rectangular (hm : Solution q j M) (hn : Solution p l N) {d : Matrix α β ℂ}
    (hs : ∀ i, q i*d = d*p i) (hj : ∀ i, j i*d = d*l i) (n : ℕ) (a b : Fin 2) :
    M n a b*d = d*N n a b := by
  have h : Solution (fun i => (q i,p i)) (fun i => (j i,l i)) fun n => Matrix.of fun a b => (M n a b,N n a b) :=
    Solution.of_images (AlgHom.fst ℂ (Mat α) (Mat β)) (AlgHom.snd ℂ (Mat α) (Mat β))
      (fun x h₁ h₂ => Prod.ext h₁ h₂) hm hn
  have h' := h.map (beside α β)
  let D : Mat (α ⊕ β) := fromBlocks 0 d 0 0
  have hD {X : Mat α} {Y : Mat β} (h : X*d = d*Y) : D*beside α β (X,Y) = beside α β (X,Y)*D := by
    change fromBlocks 0 d 0 0*fromBlocks X 0 0 Y = fromBlocks X 0 0 Y*fromBlocks 0 d 0 0
    simp [fromBlocks_multiply,h]
  have ht := h'.transport h' (d:=D) (fun i => hD (hs i)) (fun i => hD (hj i)) n
  have he := congrFun (congrFun ht a) b
  rw [scalar_mul,mul_scalar] at he
  have he' : fromBlocks (0 : Mat α) d 0 (0 : Mat β)*fromBlocks (M n a b) 0 0 (N n a b) =
      fromBlocks (M n a b) 0 0 (N n a b)*fromBlocks 0 d 0 0 := he
  rw [fromBlocks_multiply,fromBlocks_multiply] at he'
  have h₂ := congrArg toBlocks₁₂ he'
  simpa using h₂.symm

end Fundamental

section Slides
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (d : Matrix α β ℂ)

/-- The entries of two matrices in the second factor are related by a map of the first. -/
def Slides {κ : Type} (X : Matrix (α × κ) (α × κ) ℂ) (Y : Matrix (β × κ) (β × κ) ℂ) : Prop :=
  ∀ i j, (Matrix.of fun a b => X (a,i) (b,j))*d = d*Matrix.of fun a b => Y (a,i) (b,j)

variable {d} {κ : Type} {X X' : Matrix (α × κ) (α × κ) ℂ} {Y Y' : Matrix (β × κ) (β × κ) ℂ}

theorem Slides.add (h : Slides d X Y) (h' : Slides d X' Y') : Slides d (X+X') (Y+Y') := fun i j => by
  have h₁ := h i j
  have h₂ := h' i j
  change (Matrix.of (fun a b => X (a,i) (b,j))+Matrix.of fun a b => X' (a,i) (b,j))*d =
    d*(Matrix.of (fun a b => Y (a,i) (b,j))+Matrix.of fun a b => Y' (a,i) (b,j))
  rw [Matrix.add_mul,Matrix.mul_add,h₁,h₂]

theorem Slides.smul (h : Slides d X Y) (c : ℂ) : Slides d (c•X) (c•Y) := fun i j => by
  change (c•Matrix.of (fun a b => X (a,i) (b,j)))*d = d*(c•Matrix.of fun a b => Y (a,i) (b,j))
  rw [Matrix.smul_mul,Matrix.mul_smul,h i j]

theorem Slides.zero : Slides d (0 : Matrix (α × κ) (α × κ) ℂ) 0 := fun i j => by
  change (0 : Mat α)*d = d*(0 : Mat β)
  rw [Matrix.zero_mul,Matrix.mul_zero]

theorem Slides.sum {ι : Type*} (s : Finset ι) {X : ι → Matrix (α × κ) (α × κ) ℂ}
    {Y : ι → Matrix (β × κ) (β × κ) ℂ} (h : ∀ i ∈ s, Slides d (X i) (Y i)) :
    Slides d (∑ i ∈ s, X i) (∑ i ∈ s, Y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Slides.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Slides.mul [Fintype κ] (h : Slides d X Y) (h' : Slides d X' Y') : Slides d (X*X') (Y*Y') := fun i j => by
  have hp {α : Type} [Fintype α] (X X' : Matrix (α × κ) (α × κ) ℂ) :
      (Matrix.of fun a b => (X*X') (a,i) (b,j)) =
        ∑ k, (Matrix.of fun a b => X (a,i) (b,k))*Matrix.of fun a b => X' (a,k) (b,j) := by
    ext a b
    rw [Matrix.sum_apply,Matrix.of_apply,Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_comm]
    rfl
  rw [hp,hp,Matrix.sum_mul,Matrix.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_assoc,h' k j,← Matrix.mul_assoc,h i k,Matrix.mul_assoc]

theorem Slides.one [DecidableEq κ] : Slides d (1 : Matrix (α × κ) (α × κ) ℂ) 1 := fun i j => by
  have hp {α : Type} [DecidableEq α] : (Matrix.of fun a b => (1 : Matrix (α × κ) (α × κ) ℂ) (a,i) (b,j)) =
      if i = j then 1 else 0 := by
    ext a b
    by_cases h : i = j <;> simp [Matrix.one_apply,h]
  rw [hp,hp]
  split_ifs <;> simp

theorem Slides.prod [Fintype κ] [DecidableEq κ] {ι : Type*} (l : List ι) {X : ι → Matrix (α × κ) (α × κ) ℂ}
    {Y : ι → Matrix (β × κ) (β × κ) ℂ} (h : ∀ i ∈ l, Slides d (X i) (Y i)) :
    Slides d (l.map X).prod (l.map Y).prod := by
  induction l with
  | nil => exact Slides.one
  | cons a l ih =>
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons]
    exact (h a List.mem_cons_self).mul (ih fun i hi => h i (List.mem_cons_of_mem _ hi))

variable {M : ℕ → Block (Mat α)} {N : ℕ → Block (Mat β)}

/-- The two windows have the same register matrix up to the map between them. -/
theorem Slides.trial (h : ∀ n a b, M n a b*d = d*N n a b) (p s : ℕ) (z : ℂ) :
    Slides d (reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _) (Symmetric.trial M p s z))
      (reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _) (Symmetric.trial N p s z)) := by
  have h₁ (n : ℕ) : Slides d (physical M n) (physical N n) := fun i j => by
    change ((2:ℂ)⁻¹^n•M n i j)*d = d*((2:ℂ)⁻¹^n•N n i j)
    rw [Matrix.smul_mul,Matrix.mul_smul,h]
  have h₂ (i : Fin s) (n : ℕ) : Slides d (Symmetric.coefficients M s i n) (Symmetric.coefficients N s i n) := by
    intro x y
    have hp {α : Type} [Fintype α] [DecidableEq α] (X : Matrix (α × Fin 2) (α × Fin 2) ℂ) :
        (Matrix.of fun a b => thA (r:=s) i X (a,x) (b,y)) =
          if y = Function.update x i (y i) then Matrix.of fun a b => X (a,x i) (b,y i) else 0 := by
      ext a b
      rw [Matrix.of_apply,thA_apply,thF]
      split_ifs <;> rfl
    rw [Symmetric.coefficients,Symmetric.coefficients,hp,hp]
    split_ifs
    · exact h₁ n _ _
    · rw [Matrix.zero_mul,Matrix.mul_zero]
  have h₃ : Slides d (Doublet.fuse (Symmetric.coefficients M s) label (Doublet.order p s) z)
      (Doublet.fuse (Symmetric.coefficients N s) label (Doublet.order p s) z) :=
    Slides.prod _ fun i _ => Slides.sum _ fun k _ => (h₂ i k).smul _
  intro i j
  have hc (β : Type) [Fintype β] [DecidableEq β] (Y : PairM β (Cfg 2 s)) :
      (Matrix.of fun a b => (contraction β s Y) (i,a) (j,b)) =
        ∑ x, ∑ y, (star (symJ 2 s x i)*symJ 2 s y j)•Matrix.of fun a b => Y (a,x) (b,y) :=
    contraction_slice s Y i j
  change (Matrix.of fun a b => (contraction α s _) (i,a) (j,b))*d =
    d*Matrix.of fun a b => (contraction β s _) (i,a) (j,b)
  rw [hc,hc]
  simp only [Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [h₃ x y]

/-- The same statement as an identity of matrices. -/
theorem trial_slide (h : ∀ n a b, M n a b*d = d*N n a b) (p s : ℕ) (z : ℂ) :
    Symmetric.trial M p s z*((1 : Mat (SymIdx 2 s)) ⊗ₖ d) =
      ((1 : Mat (SymIdx 2 s)) ⊗ₖ d)*Symmetric.trial N p s z := by
  ext ⟨i,a⟩ ⟨j,b⟩
  have he := congrFun (congrFun (Slides.trial h p s z i j) a) b
  have h₁ : (Symmetric.trial M p s z*((1 : Mat (SymIdx 2 s)) ⊗ₖ d)) (i,a) (j,b) =
      ∑ x, Symmetric.trial M p s z (i,a) (j,x)*d x b := by
    simp only [Matrix.mul_apply,Fintype.sum_prod_type,kronecker_apply,Matrix.one_apply,ite_mul,one_mul,
      zero_mul,mul_ite,mul_zero]
    rw [Finset.sum_eq_single j (fun c _ hc => by simp [hc]) (by simp)]
    simp
  have h₂ : (((1 : Mat (SymIdx 2 s)) ⊗ₖ d)*Symmetric.trial N p s z) (i,a) (j,b) =
      ∑ x, d a x*Symmetric.trial N p s z (i,x) (j,b) := by
    simp only [Matrix.mul_apply,Fintype.sum_prod_type,kronecker_apply,Matrix.one_apply,ite_mul,one_mul,
      zero_mul]
    rw [Finset.sum_eq_single i (fun c _ hc => by simp [hc.symm]) (by simp)]
    simp
  rw [h₁,h₂]
  exact he

end Slides
end Kpz.Yangian.Corrected
