import Kpz.ThermalRegister.ResidualLaw
import Kpz.ThermalTransport.RightDecay
import Kpz.ThermalTransport.RegisterMoment

/-!
# Absorption in the Gibbs state on an interval

The renewal expansion is independent of the register. Its estimate
gives one rate for both orientations, for all choices of the auxiliary
spin, and for every absorption time at least one.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister

open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
  (A : Rep S.𝔤 α)

variable {A} {Sec : LaxData.Sectors A.T}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {U : Matrix (α × ι) (α × ι) ℂ} {P : Matrix ι ι ℂ}


open Real Kpz.Experiment Kpz.Singlet

variable [NeZero d] (η : Bond d) (β : ℝ)

/-- Conversion of a singleton bound on block products to a bound in the
finite Gibbs norm. The constants are uniform in the register dimension. -/
def ThermalRate (c H : ℝ) : Prop :=
  ∀ {γ : Type} [Fintype γ] [DecidableEq γ] [Nonempty γ] {M : ℝ}, 1 ≤ M →
  ∀ (D : ℝ) (X : ∀ n, Joint γ d n),
    (∀ js : List ℕ, square (X (chain η β js).len) (chain η β js).mat ≤
      exp 1 * D^4 * exp (-(hits 1 1 js:ℝ)/M)) →
    ∀ k : ℕ, thermal η β (X (k+1)) ≤
      H * D^2 * exp (-c*((k:ℝ)+1)/M)

theorem thermal_rate : ∃ c H : ℝ, 0 < c ∧ 0 < H ∧ ThermalRate η β c H := by
  obtain ⟨σ⟩ := scale_exists η β
  let L := law η β σ
  obtain ⟨c,H,hc,hH,h⟩ := uniform_discount L
  have hH' := zero_lt_one.trans_le hH
  refine ⟨c/2,sqrt (exp 1 * H),by positivity,by positivity,?_⟩
  intro γ _ _ _ M hM D X hx k
  have hs (n : ℕ) : square (X n) (freeState η β n) ≤
      exp 1 * D^4 * (H * exp (-c*n/M)) := by
    rw [free_pieces_apply η β σ (fun n => square (X n))]
    apply le_trans _ (mul_le_mul_of_nonneg_left (h M hM n) (by positivity :
      (0:ℝ) ≤ exp 1 * D^4))
    rw [Finset.mul_sum]
    refine sum_le_sum fun js _ => ?_
    rw [mul_left_comm (exp 1 * D^4)]
    exact mul_le_mul_of_nonneg_left (hx js) (L.conditioned_pos _ _).le
  apply le_of_sq_le_sq _ (by positivity)
  have h' := hs (k+1)
  rw [square, average_apply, freeState_eval, Nat.cast_add, Nat.cast_one] at h'
  rw [thermal_sq, free, gibbs_joint, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
    sq (exp _), ← exp_add,
    show -(c/2)*((k:ℝ)+1)/M + -(c/2)*(k+1)/M = -c*(k+1)/M by ring]
  exact h'.trans_eq (by ring)

variable {η β} [Nonempty α] {R : Gate α d} {B M c H : ℝ}

theorem Scales.rate (C : Scales (A := A) Sec R B) (he : η.h = toCfg S.h)
    (hr : Rotates R A S.V) (h : ThermalRate η β c H)
    (L : Blocks C.grading (stepKernel (A := A) η β R Sec) M)
    (a b : α) (k : ℕ) :
    let X := Matrix.single a b (1:ℂ)
    let bound := H * (B * Fintype.card α)^2 * exp (-c*((k:ℝ)+1)/M)
    thermal η β (residual (registerSweep R X (k+1))) ≤ bound ∧
    thermal η β (residual (rightRegister R X (k+1))) ≤ bound := by
  let X := Matrix.single a b (1:ℂ)
  constructor
  · apply h L.size _ (fun n => residual (registerSweep R X n)) _ k
    intro js
    have ht := (symmetric_chain he hr β js).residual_le Sec
      (fun i => (C.chain_estimate he hr β L js i).1) X
    rw [show hn X ^ 2 = 1 from hn_unit a b, mul_one, vcj_apply, ← auxHom_apply] at ht
    exact ht
  · apply h L.size _ (fun n => residual (rightRegister R X n)) _ k
    intro js
    have ht := (symmetric_chain he hr β js).inverse.residual_le Sec
      (fun i => (C.chain_estimate he hr β L js i).2) X
    rw [show hn X ^ 2 = 1 from hn_unit a b, mul_one, vcj_apply, ← auxHom_apply,
      conjTranspose_conjTranspose] at ht
    exact ht

end Kpz.ThermalRegister
