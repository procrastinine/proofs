import Kpz.ModeExclusion.PulseCombined
import Kpz.ModeExclusion.PulseSpacing

/-!
# Balancing the two averaging lengths

A long spatial average of size s⁶²N² cuts the one-row errors. The
short average, of order s⁻²⁴N², bounds the covariance of a spin
charge on each level of subdivision. If the scalar interval contains
at least s⁶⁴ cells, the displacement divided by its central-limit
normalization is at most a fixed constant times s⁻¹.
-/
noncomputable section
open Filter Topology MeasureTheory Real Set
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell Kpz.LaxFamily
open scoped NNReal ENNReal

namespace Kpz.ModeExclusion.Quantum

variable {d n k m : ℕ} {S : Kpz.LaxFamily.Setting n d}
    {N b v ε δ C H B t s : ℝ} {c : Cutoff} {J : ℕ}

open Kpz.ModeExclusion.Poisson Kpz.Fibre
open RectangleModule Kpz.Rows Kpz.Setting
set_option maxRecDepth 4096
variable [NeZero d] [NeZero (d-1)] {hS : IsDefiningSU S}
  {a b₀ : ℕ} {hb : UniformBounds c d B} {hs : 4 < s}


def stackFactor (S : Kpz.LaxFamily.Setting n d) (B t : ℝ) :=
  oneFactor S B t + ((476+1)/2 + 3*exp 1/2)*((2*n:ℝ)^2*n*4) + (n*spinFactor S)^2/2

omit [NeZero d] [NeZero (d-1)] in
lemma oneFactor_nonneg (S : Kpz.LaxFamily.Setting n d) (hB : 1 ≤ B) (t : ℝ) :
    0 ≤ oneFactor S B t := by
  have := envelopeFactor_pos S
  unfold oneFactor
  positivity

omit [NeZero d] [NeZero (d-1)] in
lemma stackFactor_nonneg (S : Kpz.LaxFamily.Setting n d) (hB : 1 ≤ B) (t : ℝ) :
    0 ≤ stackFactor S B t := by
  have := oneFactor_nonneg S hB t
  unfold stackFactor
  positivity

omit [NeZero d] [NeZero (d-1)] in
lemma balance_first (hB : 1 ≤ B) (hs' : 1 ≤ s) (hn : 0 < N) (hm : s^62*N^2 ≤ m) :
    oneFactor S B t * (N/√m) * ((s^6)⁻¹/(s^68)⁻¹) ≤ oneFactor S B t*s^31 := by
  have h₁ : 0 < (m:ℝ) := lt_of_lt_of_le (by positivity) hm
  have h₂ : N / √m ≤ (s^31)⁻¹ := by
    rw [div_le_iff₀ (by positivity),←div_eq_inv_mul,le_div_iff₀ (by positivity),
      Real.le_sqrt (by positivity) (by positivity),mul_pow,←pow_mul,mul_comm]
    exact hm
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₂ (oneFactor_nonneg S hB t))
    (by positivity : 0 ≤ (s^6)⁻¹/(s^68)⁻¹)).trans_eq ?_
  field_simp

omit [NeZero d] [NeZero (d-1)] in
lemma balance_second (n : ℕ) (hs' : 1 ≤ s) (hk : N^2/k ≤ 4*s^24)
    (hJ : (J:ℝ) ≤ 476*s) :
    (((J:ℝ)+1)/2 + 3*exp 1/2)*priceFactor n s N k ≤
      ((476+1)/2 + 3*exp 1/2)*((2*n:ℝ)^2*n*4)*s^31 := by
  have h₁ : ((J:ℝ)+1)/2+3*exp 1/2 ≤ ((476+1)/2+3*exp 1/2)*s := by
    linarith only [hJ,hs',mul_le_mul_of_nonneg_left hs' (exp_pos 1).le]
  have h₂ : priceFactor n s N k ≤ (2*n:ℝ)^2*n*4*s^25 := by
    unfold priceFactor
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hk (by positivity)) (by positivity)) (by positivity)).trans_eq ?_
    ring
  refine (mul_le_mul h₁ h₂ (by unfold priceFactor;positivity) (by positivity)).trans ?_
  have hx := pow_le_pow_right₀ hs' (show 26 ≤ 31 by norm_num)
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hx
    (by positivity : 0 ≤ ((476+1)/2 + 3*exp 1/2)*((2*n:ℝ)^2*n*4)))

omit [NeZero d] [NeZero (d-1)] in
lemma balance (S : Kpz.LaxFamily.Setting n d) (hB : 1 ≤ B)
    (hs' : 1 ≤ s) (hn : 0 < N) (hm : s^62*N^2 ≤ m) (hk : N^2/k ≤ 4*s^24)
    (hJ : (J:ℝ) ≤ 476*s) :
    displacementBudget S B t s N (s^6)⁻¹ k m J ≤ stackFactor S B t*s^31 := by
  rw [stackFactor,add_mul,add_mul,displacementBudget]
  exact add_le_add (add_le_add (balance_first hB hs' hn hm) (balance_second n hs' hk hJ))
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hs'))

end Kpz.ModeExclusion.Quantum
