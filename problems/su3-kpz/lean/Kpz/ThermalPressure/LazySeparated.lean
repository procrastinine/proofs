import Kpz.ThermalPressure.LazySymmetry

/-!
# A conserved endpoint defect acts on the register alone
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open scoped InnerProductSpace

namespace HalfLine
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]

variable {η : Bond d} {β : ℝ} {G : GibbsLimit η β} {R : Gate α d} {T : Train η R}

variable {r m : ℕ} {A Y : Joint α d (edges n+1)}
variable {X Z : Joint α d (edges n+1)} {B : ℝ}

variable {V : CutSeries α d} {M D L q ε : ℝ}

open Kpz.Profile (normalizedHS normalizedHS_nonneg normalizedHS_sq)

open Kpz.Yangian.Mixed Kpz.ThermalCurrent.Reach Block

variable {N : ℕ} {A : Fin N → Matrix α α ℂ} {P : Fin N → One d} {U : ℝ}

section

variable {X Y : PairM α (Fin d)}

omit [Nonempty α] [NeZero d] in
lemma inject_site (i : Fin n) : Function.Injective (thA (α:=α) (d:=d) i) := by
  intro X Y he
  ext ⟨a,j⟩ ⟨b,k⟩
  have h := congrFun (congrFun he (a,fun _ => j)) (b,Function.update (fun _ => j) i k)
  simpa only [thA_apply,thF,Function.update_self,ite_true] using h

omit [Nonempty α] in
lemma separate (he : thA (0:Fin 2) X = thA (1:Fin 2) Y) :
    ∃ W : Matrix α α ℂ, X = auxHom α (Fin d) W ∧ Y = auxHom α (Fin d) W := by
  let W := Matrix.of fun a b => Y (a,0) (b,0)
  have hx : X = auxHom α (Fin d) W := by
    ext ⟨a,i⟩ ⟨b,j⟩
    let f : Cfg d 2 := Function.update 0 (0:Fin 2) i
    let g : Cfg d 2 := Function.update f (0:Fin 2) j
    have h : (g = Function.update f (1:Fin 2) (g 1)) ↔ i = j := by
      constructor
      · intro hh
        have h' := congrFun hh 0
        symm
        simpa [g,f] using h'
      rintro rfl
      have h' : g = f := by simp [g,f]
      rw [h',Function.update_eq_self]
    have ht := congrFun (congrFun he (a,f)) (b,g)
    have hf : f 0 = i := by simp [f]
    have hg : g 0 = j := by simp [g]
    have hh : f 1 = 0 := by simp [f]
    have hk : g 1 = 0 := by simp [g,f]
    change (if g = Function.update f 0 (g 0) then X (a,f 0) (b,g 0) else 0) =
      if g = Function.update f 1 (g 1) then Y (a,f 1) (b,g 1) else 0 at ht
    simp only [h] at ht
    simp only [hf,hg,hh,hk] at ht
    rw [ite_eq_left (show g = Function.update f (0:Fin 2) j by rfl)] at ht
    rw [ht,auxHom_apply,kronecker_apply,Matrix.one_apply]
    simp [W,mul_ite]
  refine ⟨W,hx,inject_site (1:Fin 2) ?_⟩
  rw [← he,hx,thA_aux,thA_aux]

omit [Nonempty α] in
lemma endpoints (R : Gate α d)
    (h₁ : SemiconjBy (R.Ug (r:=1)) (thA 0 X) (thA 0 Y))
    (h₂ : SemiconjBy (R.Ug (r:=2)) (thA 0 X) (thA 1 Y)) :
    ∃ W ∈ silent R, X = auxHom α (Fin d) W ∧ Y = auxHom α (Fin d) W := by
  have ht : R.R * X = Y * R.R := by
    apply inject_site (0:Fin 1)
    rw [map_mul,map_mul]
    rw [R.Ug_one] at h₁
    exact h₁.eq
  have hv (j : Fin 2) :
      R.Rg j * thA j X = thA j Y * R.Rg j := by
    rw [Gate.Rg,← map_mul,← map_mul,ht]
  have hs := h₂.eq
  rw [R.Ug_two,Matrix.mul_assoc,hv,← Matrix.mul_assoc,← Matrix.mul_assoc,← hv] at hs
  have hxy := congrArg (fun Z => (R.Rg (1:Fin 2))ᴴ * Z * (R.Rg 0)ᴴ) hs
  simp only [Matrix.mul_assoc,(R.Rg_unitary _).2,Matrix.mul_one] at hxy
  rw [← Matrix.mul_assoc,(R.Rg_unitary _).1,Matrix.one_mul,← Matrix.mul_assoc,
    (R.Rg_unitary _).1,Matrix.one_mul] at hxy
  obtain ⟨W,hY,hX⟩ := separate hxy
  rw [hX,hY] at ht
  exact ⟨W,ht.symm,hX,hY⟩

end

end HalfLine

end Kpz.ThermalPressure

