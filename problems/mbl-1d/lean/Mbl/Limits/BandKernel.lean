module

public import Mbl.Limits.Frequency

/-!
# A frequency cutoff from small time steps

The imaginary part of the time-step multiplier controls a bounded
sinc cutoff. As the step tends to zero the cutoff tends to the square
of frequency divided by the threshold, capped at one. Its integral
controls the mass outside the prescribed band, including the boundary.
-/

@[expose] public section

noncomputable section

namespace Mbl.Limits

open MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate
open BoundedContinuousFunction

namespace Band

variable {t w c : ℝ}

/-- A bounded continuous approximation to a quadratic frequency cutoff. -/
def kernel (t w ω : ℝ) : ℝ := min 1 ((ω * Real.sinc (t * ω) / w) ^ 2)

lemma continuous_kernel (t w : ℝ) : Continuous (kernel t w) := by
  unfold kernel
  fun_prop

lemma kernel_bound (t w ω : ℝ) : ‖kernel t w ω‖ ≤ 1 := by
  have hp : 0 ≤ kernel t w ω := le_min zero_le_one (sq_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg hp]
  exact min_le_left _ _

lemma kernel_integrable (ν : ProbabilityMeasure ℝ) (t w : ℝ) :
    Integrable (kernel t w) (ν : Measure ℝ) :=
  (integrable_const (1 : ℝ)).mono' (continuous_kernel t w).aestronglyMeasurable
    (Eventually.of_forall (kernel_bound t w))

lemma step (ht : 0 < t) (hw : 0 < w) (ω : ℝ) :
    |ω * Real.sinc (t * ω) / w| ≤ ‖innerProbChar t ω - 1‖ / (t*w) := by
  have he : ω * Real.sinc (t * ω) / w = Real.sin (t*ω) / (t*w) := by
    by_cases he : ω = 0
    · simp [he]
    rw [Real.sinc_of_ne_zero (mul_ne_zero ht.ne' he)]
    field_simp
  rw [he, abs_div, abs_of_pos (mul_pos ht hw)]
  apply div_le_div_of_nonneg_right _ (mul_pos ht hw).le
  have hu := Complex.abs_im_le_norm (innerProbChar t ω - 1)
  rw [Complex.sub_im, Complex.one_im, sub_zero, innerProbChar_apply,
    Complex.exp_ofReal_mul_I_im, Real.inner_apply] at hu
  rw [innerProbChar_apply, Real.inner_apply, mul_comm t ω]
  exact hu

lemma young (hc : 0 < c) (a b : ℝ) :
    (a+b)^2 ≤ (1+c)*a^2 + (1+c⁻¹)*b^2 := by
  field_simp
  nlinarith [sq_nonneg (c*a-b)]

/-- A scalar estimate for the error and time increment of a trial polynomial. -/
lemma kernel_le (ht : 0 < t) (hw : 0 < w) (hc : 0 < c) (ω : ℝ) (z : ℂ) :
    kernel t w ω ≤ (1+c) * ‖1-z‖^2 +
      (1+c⁻¹) * (‖innerProbChar t ω * z - z‖ / (t*w))^2 := by
  let r := min 1 |ω * Real.sinc (t * ω) / w|
  have hr : 0 ≤ r := le_min zero_le_one (abs_nonneg _)
  have hr1 : r ≤ 1 := min_le_left _ _
  have hr2 : r ≤ ‖innerProbChar t ω - 1‖ / (t*w) :=
    (min_le_right _ _).trans (step ht hw ω)
  have hk : kernel t w ω ≤ r^2 := by
    unfold r kernel
    rcases le_total 1 |ω * Real.sinc (t*ω) / w| with he | he
    · rw [min_eq_left he, one_pow]
      exact min_le_left _ _
    · rw [min_eq_right he, sq_abs]
      exact min_le_right _ _
  have hz : 1 ≤ ‖1-z‖ + ‖z‖ := by
    simpa only [sub_add_cancel, norm_one] using norm_add_le (1-z) z
  apply le_trans hk
  refine le_trans (pow_le_pow_left₀ hr ?_ 2) (young hc _ _)
  rw [show innerProbChar t ω * z - z = (innerProbChar t ω - 1) * z by ring,
    norm_mul, mul_div_right_comm]
  calc
    r ≤ r * (‖1-z‖ + ‖z‖) := le_mul_of_one_le_right hr hz
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hr1)
        (mul_le_mul_of_nonneg_right hr2 (norm_nonneg _))

lemma kernel_limit (ν : ProbabilityMeasure ℝ) (w : ℝ) :
    Tendsto (fun t => ∫ ω, kernel t w ω ∂(ν : Measure ℝ)) (𝓝[>] 0)
      (𝓝 (∫ ω, kernel 0 w ω ∂(ν : Measure ℝ))) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun t => (continuous_kernel t w).aestronglyMeasurable)
    (Eventually.of_forall fun t => Eventually.of_forall (kernel_bound t w))
    (integrable_const _) (Eventually.of_forall fun ω => ?_)
  have hc : Continuous (fun t => kernel t w ω) := by unfold kernel; fun_prop
  exact hc.continuousWithinAt

/-- The hard frequency cutoff follows by comparison with the limiting kernel. -/
lemma mass_le (ν : ProbabilityMeasure ℝ) (hw : 0 < w) :
    (ν : Measure ℝ).real {ω | w ≤ |ω|} ≤ ∫ ω, kernel 0 w ω ∂(ν : Measure ℝ) := by
  have hm : MeasurableSet {ω : ℝ | w ≤ |ω|} := measurableSet_le measurable_const
    continuous_abs.measurable
  have he : (ν : Measure ℝ).real {ω | w ≤ |ω|} =
      ∫ ω, ({ω : ℝ | w ≤ |ω|}).indicator (fun _ => 1) ω ∂(ν : Measure ℝ) := by
    rw [integral_indicator hm, setIntegral_const, smul_eq_mul, mul_one]
  rw [he]
  refine integral_mono ((integrable_const _).indicator hm) (kernel_integrable ν 0 w) ?_
  intro ω
  by_cases h : w ≤ |ω|
  · rw [Set.indicator_of_mem h, kernel, zero_mul, Real.sinc_zero, mul_one]
    have he : 1 ≤ |ω / w| := by rw [abs_div, abs_of_pos hw, one_le_div hw]; exact h
    exact le_min le_rfl (by nlinarith [sq_abs (ω/w)])
  · rw [Set.indicator_of_notMem h]
    exact le_min zero_le_one (sq_nonneg _)

end Band

end Mbl.Limits
