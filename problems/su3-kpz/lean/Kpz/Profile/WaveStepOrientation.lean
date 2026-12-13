module

public import Kpz.Profile.WaveStepSign

/-!
# Orientation of the limiting step

Every nonzero frequency dilates the mixed sine integral by the radius
|ω|^(2/3). Averaging a tangent line to x/(x+r) at the mean radius
therefore gives a positive lower bound for the retained step.
-/

@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory FourierTransform SchwartzMap
open scoped Topology ENNReal

namespace Kpz.Profile.Step

variable (μ : ProbabilityMeasure ℝ) {x : ℝ}

lemma kernel_integrable (x : ℝ) :
    Integrable (fun ω => kernel (x / radius ω)) (μ : Measure ℝ) := by
  refine (integrable_const (110:ℝ)).mono' (profile_integrand x).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs]
  exact kernel_bound _

lemma retained_integrable (x : ℝ) : Integrable (retained x) (μ : Measure ℝ) :=
  (integrable_const 1).sub (((kernel_integrable μ x).const_mul 2).div_const π)

theorem retained_average (x : ℝ) :
    (∫ ω, retained x ω ∂(μ : Measure ℝ)) = 1 - 2 * profile μ x := by
  unfold retained profile
  rw [integral_sub (integrable_const _) (((kernel_integrable μ x).const_mul 2).div_const _),
    integral_const,probReal_univ,one_smul,integral_div,integral_const_mul,mul_div_assoc]

private lemma tangent {m r : ℝ} (hx : 0 < x) (hm : 0 ≤ m) (hr : 0 ≤ r) :
    x/(x+m) - x/(x+m)^2*(r-m) ≤ x/(x+r) := by
  field_simp
  nlinarith [mul_nonneg hx.le (sq_nonneg (r-m))]

lemma retained_upper (hx : 0 < x) : 1 - 2*profile μ x ≤ 2-1/400 := by
  rw [← retained_average]
  simpa using integral_mono (retained_integrable μ x) (integrable_const (2-1/400:ℝ))
    (fun ω => (retained_sign hx ω).2)

lemma retained_lower (hi : Integrable radius (μ : Measure ℝ)) (hx : 0 < x) :
    1/400 * (x/(x+∫ ω, radius ω ∂(μ : Measure ℝ))) ≤ 1 - 2*profile μ x := by
  let m := ∫ ω, radius ω ∂(μ : Measure ℝ)
  have hm : 0 ≤ m := integral_nonneg radius_nonneg
  have ht (ω : ℝ) :
      1/400 * (x/(x+m) - x/(x+m)^2*(radius ω - m)) ≤ retained x ω :=
    (mul_le_mul_of_nonneg_left (tangent hx hm (radius_nonneg ω)) (by norm_num)).trans
      (retained_sign hx ω).1
  have hu := hi.sub' (integrable_const m)
  have hr := hu.const_mul (x/(x+m)^2)
  have he := integral_mono (((integrable_const (x/(x+m))).sub' hr).const_mul (1/400:ℝ))
    (retained_integrable μ x) ht
  rw [integral_const_mul,integral_sub (integrable_const _) hr,integral_const_mul,
    integral_sub hi (integrable_const _),integral_const,integral_const,probReal_univ,
    one_smul,one_smul,retained_average] at he
  simpa [m] using he

theorem profile_strict (hi : Integrable radius (μ : Measure ℝ)) (x : ℝ) :
    |profile μ x| < 1/2 := by
  have hp (y : ℝ) (hy : 0 < y) : |profile μ y| < 1/2 := by
    have hm : 0 ≤ ∫ ω, radius ω ∂(μ : Measure ℝ) := integral_nonneg radius_nonneg
    have h := lt_of_lt_of_le (by positivity) (retained_lower μ hi hy)
    exact abs_lt.mpr (by constructor <;> linarith [retained_upper μ hy])
  rcases lt_trichotomy x 0 with h|h|h
  · simpa [profile_odd] using hp (-x) (neg_pos.mpr h)
  · simp [h,profile_zero]
  exact hp x h

theorem retained_average_linear (h₀ : ∀ᵐ ω ∂(μ : Measure ℝ), ω ≠ 0)
    (hi : Integrable (fun ω => (radius ω)⁻¹) (μ : Measure ℝ)) (hx : 0 < x) :
    1 - 2*profile μ x ≤ (14/π) * x * ∫ ω, (radius ω)⁻¹ ∂(μ : Measure ℝ) := by
  rw [← retained_average,← integral_const_mul]
  exact integral_mono_ae (retained_integrable μ x) (hi.const_mul _) (h₀.mono
    (fun _ hω => retained_linear hx hω))

end Kpz.Profile.Step
