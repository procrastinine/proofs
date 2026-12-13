import Kpz.Profile.WaveFrequencyConstraint

/-!
# Strictness of the first moment bound away from a large zero atom

At the optimizing row parameters, the intercept in the affine
bound survives subtraction of the first moment. The remaining
bounded test tends to the indicator of zero. Thus saturation
would require an atom of mass at least one over the square root
of two at zero frequency.
-/

noncomputable section

open Real Matrix MeasureTheory Filter Set
open scoped Topology ENNReal

namespace Kpz.Profile

open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G : ℝ → ℝ} {μ ν : ProbabilityMeasure ℝ}

namespace Frequency

lemma correction_limit (x : ℝ) :
    Tendsto (fun β : ℝ => sqrtCorrection β x) atTop
      (𝓝 (({0} : Set ℝ).indicator (fun _ => (1:ℝ)) x)) := by
  by_cases hx : x = 0
  · subst x
    simp [sqrtCorrection]
  rw [indicator_of_notMem (show x ∉ ({0} : Set ℝ) from hx)]
  have hi : Tendsto (fun β : ℝ => β*|x|) atTop atTop :=
    tendsto_id.atTop_mul_const (abs_pos.mpr hx)
  have ht : Tendsto (fun β : ℝ => Real.sqrt (1+β^2*x^2) + |β| * |x|) atTop atTop :=
    tendsto_atTop_mono (fun β => (mul_le_mul_of_nonneg_right (le_abs_self β)
      (abs_nonneg x)).trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))) hi
  refine (tendsto_inv_atTop_zero.comp ht).congr (fun β => ?_)
  change (Real.sqrt (1+β^2*x^2) + |β| * |x|)⁻¹ = Real.sqrt (1+β^2*x^2) - |β| * |x|
  have hs : 0 < Real.sqrt (1+β^2*x^2) := by positivity
  rw [inv_eq_one_div,div_eq_iff (by positivity),mul_comm (_ - _) (_ + _),←sq_sub_sq,
    Real.sq_sqrt (by positivity),mul_pow,sq_abs,sq_abs]
  ring

theorem correction_integral_limit (μ : ProbabilityMeasure ℝ) :
    Tendsto (fun β : ℝ => ∫ x, sqrtCorrection β x ∂μ) atTop
      (𝓝 ((μ : Measure ℝ).real {0})) := by
  have he : (μ : Measure ℝ).real {0} =
      ∫ x, ({0}:Set ℝ).indicator (fun _ => (1:ℝ)) x ∂μ := by
    rw [integral_indicator_const _ (measurableSet_singleton _),smul_eq_mul,mul_one]
  rw [he]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
    (.of_forall fun β => (sqrtCorrection β).continuous.aestronglyMeasurable)
    (.of_forall fun β => .of_forall fun x => ?_) (integrable_const _) (.of_forall correction_limit)
  change ‖Real.sqrt (1+β^2*x^2) - |β| * |x|‖ ≤ 1
  rw [Real.norm_of_nonneg (sqrt_bounds β x).1]
  exact (sqrt_bounds β x).2

end Frequency

theorem StrongLimit.frequency_first_strict_rectangle (h : StrongLimit q G) (hd : 2 ≤ d)
    (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (hμ : FrequencyLaw G μ)
    {a : ℕ} (ha₁ : 1 ≤ a) (ha : a ≤ d) (hzero : (μ : Measure ℝ).real {0} < 1 / Real.sqrt 2) :
    8*Real.sqrt (2/3)/3*Optical.varianceRatio d a < freqMoment μ 1 := by
  by_contra! hle
  have hi : Integrable abs (μ : Measure ℝ) := by
    simpa only [Real.rpow_one] using
      (h.frequency_moment hd hH h0 ht hμ zero_lt_one (by norm_num)).1
  apply (not_le.mpr hzero)
  refine ge_of_tendsto (Frequency.correction_integral_limit μ) ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with β hβ
  have hb := h.frequency_first_rectangle_test hd hH h0 ht hμ ha₁ ha β
  rw [Frequency.sqrt_integral hi β,abs_of_nonneg hβ] at hb
  rw [div_le_iff₀ (by positivity)]
  linarith only [hb,mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hle hβ) (Real.sqrt_nonneg 2)]

theorem StrongLimit.frequency_first_strict (h : StrongLimit q G) (hd : 2 ≤ d)
    (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (hμ : FrequencyLaw G μ)
    (hzero : (μ : Measure ℝ).real {0} < 1 / Real.sqrt 2) :
    bd d < freqMoment μ 1 := by
  simpa only [Optical.varianceRatio_one hd,mul_one_div,div_div,bd] using
    h.frequency_first_strict_rectangle hd hH h0 ht hμ le_rfl (show 1 ≤ d by omega) hzero

end Kpz.Profile
