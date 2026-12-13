import Kpz.Profile.ScatterMomentOptimalPhase

/-!
# Strict lower bounds on the first absolute frequency moment

The three-phase estimate is effective uniformly in the number of
colours. It also gives an unconditional improvement of the one-row
bound for every rectangular height.
-/

noncomputable section
open Matrix Real MeasureTheory

namespace Kpz.Profile
open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum Optical

variable {d a : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G : ℝ → ℝ} {μ : ProbabilityMeasure ℝ}

private lemma first_nonneg (μ : ProbabilityMeasure ℝ) : 0 ≤ freqMoment μ 1 :=
  integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg x) _

theorem StrongLimit.frequency_mixed_uniform (H : StrongLimit q G)
    (hd : 2 ≤ d) (hq : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0) (hμ : FrequencyLaw G μ) :
    13/20 < freqMoment μ 1 := by
  have h := H.frequency_phase_squared hd hq h₀ ht hμ (by omega : 1 ≤ d/2) (by omega)
    (by norm_num) (varianceRatio_half hd)
    (by norm_num : (0:ℝ) < 3/4) (by norm_num : (0:ℝ) < 2/3)
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num) (by norm_num)
  apply (sq_lt_sq₀ (by norm_num : (0:ℝ) ≤ 13/20) (first_nonneg μ)).mp
  exact lt_of_lt_of_le (by norm_num) h

theorem StrongLimit.frequency_mixed_rectangle (H : StrongLimit q G)
    (hd : 2 ≤ d) (hq : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0) (hμ : FrequencyLaw G μ)
    (ha₁ : 1 ≤ a) (ha : a < d) :
    2491/1000*varianceRatio d a < freqMoment μ 1 := by
  have hc := varianceRatio_pos hd ha₁ ha
  have h := H.frequency_phase_squared hd hq h₀ ht hμ ha₁ ha hc le_rfl
    (by norm_num : (0:ℝ) < 3/4) (by norm_num : (0:ℝ) < 18/25)
    (by norm_num : (0:ℝ) ≤ 9/13)
    (by rw [le_div_iff₀ (by positivity)];linarith [varianceRatio_upper hd a]) (by norm_num)
  apply (sq_lt_sq₀ (by positivity : 0 ≤ 2491/1000*varianceRatio d a) (first_nonneg μ)).mp
  refine lt_of_lt_of_le ?_ h
  rw [mul_pow, mul_div_right_comm]
  exact mul_lt_mul_of_pos_right (by norm_num) (sq_pos_of_pos hc)

theorem StrongLimit.frequency_rectangle_strict (H : StrongLimit q G)
    (hd : 2 ≤ d) (hq : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0) (hμ : FrequencyLaw G μ)
    (ha₁ : 1 ≤ a) (ha : a < d) :
    8*Real.sqrt (2/3)/3*varianceRatio d a < freqMoment μ 1 := by
  refine lt_trans (mul_lt_mul_of_pos_right ?_ (varianceRatio_pos hd ha₁ ha))
    (H.frequency_mixed_rectangle hd hq h₀ ht hμ ha₁ ha)
  have h : Real.sqrt (2/3) ≤ 5/6 := by rw [Real.sqrt_le_iff]; norm_num
  linarith

end Kpz.Profile
