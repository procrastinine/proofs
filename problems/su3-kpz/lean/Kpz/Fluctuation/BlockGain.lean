import Kpz.Fluctuation.BlockPredict

/-!
# Strict improvement over a short block

For an initial relative mean square error at most `e`, the use of
a single fixed predictor for the outgoing colours improves the
relative error by at least half the block length times `e²`, in
units of the relaxation time.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]


open Kpz.Profile Kpz.Profile.Scatter

variable {G : Gate α d} {X F : Colours α d} {z : ℂ} {ε e : ℝ}

lemma output_bound (h : Carries G X z) (hF : separation (entries G) F ≤ d*e)
    (he : 0 ≤ e) (he' : e ≤ 1) (hp : 0 < ε) (hu : ε ≤ d * e^2 / 16) (n : ℕ)
    (hn : n * ‖z‖^2 ≤ e^2 / 100) :
    separation (output (past G n)) (predict (old F n) ε (d*(1-e))) ≤
      d * (2*e - 5/8 * e^2) := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  have h₁ := fixed_error h (hF.trans (mul_le_of_le_one_right hd.le he')) n
  have h₂ : separation (entries (past G n)) (old F n) + ε ≤
      d * e + d * e^2 * (13/80) := by
    linarith only [h₁,hF,hu,mul_le_mul_of_nonneg_left hn hd.le]
  have h₃ : 0 ≤ (d:ℝ)*(1-e) := mul_nonneg hd.le (sub_nonneg.mpr he')
  have h₄ := prediction_error (past G n) (old F n) hp h₃
  apply le_of_mul_le_mul_left _ hd
  linarith only [h₄,mul_le_mul_of_nonneg_left h₂ h₃, sq_nonneg ((d:ℝ)*e),
    mul_nonneg (sq_nonneg (d:ℝ)) (pow_nonneg he 3)]

omit [Fintype α] [DecidableEq α] [Nonempty α] [NeZero d] in
lemma gain_step {x δ r : ℝ} (he : 0 ≤ e) (he' : e ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ e^2 / 100) (hδ : δ ≤ e^2 / 100) (hδ' : 0 ≤ δ)
    (hr : 0 ≤ r) :
    (1-δ)^2 * (r*(e-x*e^2/2)) + δ * (r*(2*e-5/8*e^2)) ≤
      r*(e-(x+δ)*e^2/2) := by
  have he₂ : e^2 ≤ 1 := pow_le_one₀ he he'
  have h : δ*e + x*e^2 - δ*x*e^2/2 ≤ e^2/8 := by
    linarith only [mul_le_of_le_one_right hδ' he', mul_le_of_le_one_right hx he₂,
      hx',hδ, mul_nonneg (mul_nonneg hδ' hx) (sq_nonneg e),sq_nonneg e]
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hr hδ')]

theorem block_gain (h : Carries G X z) (hF : separation (entries G) F ≤ d*e)
    (he : 0 ≤ e) (he' : e ≤ 1) (hp : 0 < ε) (hu : ε ≤ d * e^2 / 16) (n : ℕ)
    (hn : n * ‖z‖^2 ≤ e^2 / 100) :
    blockError G F z ε (d*(1-e)) n ≤ d * (e - n * ‖z‖^2 * e^2 / 2) := by
  induction n with
  | zero => simpa only [blockError_zero,Nat.cast_zero,zero_mul,zero_div,sub_zero] using hF
  | succ n ih =>
    push_cast at hn ⊢
    have h₁ : 0 ≤ n * ‖z‖^2 := by positivity
    have h₂ : n * ‖z‖^2 ≤ e^2/100 := by linarith [sq_nonneg ‖z‖]
    refine (blockError_succ h F ε _ n).trans ?_
    refine (add_le_add (mul_le_mul_of_nonneg_left (ih h₂) (sq_nonneg _))
      (mul_le_mul_of_nonneg_left (output_bound h hF he he' hp hu n h₂) (sq_nonneg _))).trans ?_
    rw [add_mul,one_mul]
    exact gain_step he he' h₁ h₂ (by linarith) (sq_nonneg _) (by positivity)

end Kpz.Fluctuation
