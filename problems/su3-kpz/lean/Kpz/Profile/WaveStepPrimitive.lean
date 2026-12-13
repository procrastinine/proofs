import Kpz.Profile.WaveStepMixture
import Kpz.Profile.WaveSpatial
import Kpz.Profile.WaveVarianceRate

/-!
# The primitive of the step profile

For every interval the integral of the real step is minus one half
of the increment of the current covariance. The identity first holds
at finite momentum cutoff, where Fubini's theorem applies directly.
The uniform kernel bound passes it to the limit.
-/

noncomputable section

open Real Matrix MeasureTheory Filter Set FourierTransform
open scoped Topology ENNReal

namespace Kpz.Profile.Step

open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G : ℝ → ℝ} {μ : ProbabilityMeasure ℝ}

variable {a b R : ℝ}

private lemma integrated_sine (a b p c : ℝ) :
    (∫ x in a..b, sin (x*p) * (p*c)) = cos (a*p)*c - cos (b*p)*c := by
  have h (x : ℝ) (_ : x ∈ uIcc a b) :
      HasDerivAt (fun x => -(cos (x*p)*c)) (sin (x*p)*(p*c)) x := by
    simpa only [one_mul,neg_mul,neg_neg,mul_assoc] using!
      (((hasDerivAt_id' x).mul_const p).cos.mul_const c).neg
  have hi : IntervalIntegrable (fun x => sin (x*p) * (p*c)) volume a b :=
    (by fun_prop : Continuous (fun x => sin (x*p) * (p*c))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h hi]
  ring

private lemma sine_integral (hc : Continuous G) (hab : a ≤ b) (hR : 0 ≤ R) :
    (∫ x in a..b, sineTransform G R x) =
      ((∫ p in (0:ℝ)..R, cos (a*p)*G p) - ∫ p in (0:ℝ)..R, cos (b*p)*G p)/π := by
  let f (x p : ℝ) := sin (x*p) * (p*G p)
  have hf : Continuous (Function.uncurry f) := by unfold Function.uncurry f;fun_prop
  have hi : Integrable (Function.uncurry f)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc 0 R))) := by
    rw [Measure.prod_restrict]
    exact (ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      hf.continuousOn).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hj (x : ℝ) : IntervalIntegrable (fun p => cos (x*p) * G p) volume 0 R :=
    (by fun_prop : Continuous (fun p => cos (x*p) * G p)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub (hj _) (hj _)]
  unfold sineTransform
  rw [intervalIntegral.integral_div]
  simp_rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hR]
  rw [integral_integral_swap hi]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun p _ => ?_
  rw [← intervalIntegral.integral_of_le hab]
  exact integrated_sine _ _ _ _

lemma sineTransform_continuous (hc : Continuous G) (R : ℝ) :
    Continuous (sineTransform G R) := by
  apply Continuous.div_const
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x p => sin (x*p) * (p*G p)) (by unfold Function.uncurry;fun_prop) _ _

lemma gamma_half (he : Function.Even G) (x : ℝ) :
    gamma G x = 2 * (∫ p in Ioi 0, cos (x*p)*G p) / π := by
  have h : Function.Even (fun p => cos (x*p)*G p) := by
    intro p
    dsimp only
    rw [he,mul_neg,cos_neg]
  rw [gamma_eq,Nonlinear.half_integral h]

private lemma cosine_tendsto (hi : Integrable G) (x : ℝ) :
    Tendsto (fun R => ∫ p in (0:ℝ)..R, cos (x*p)*G p) atTop
      (𝓝 (∫ p in Ioi 0, cos (x*p)*G p)) := by
  have h : Integrable (fun p => cos (x*p)*G p) := hi.bdd_mul (c := 1) (by fun_prop)
    (.of_forall fun p => by rw [Real.norm_eq_abs];exact abs_cos_le_one _)
  exact intervalIntegral_tendsto_integral_Ioi 0 h.integrableOn tendsto_id

private lemma profile_primitive_le (hc : Continuous G) (he : Function.Even G)
    (hi : Integrable G) (hμ : FrequencyLaw G μ) (hab : a ≤ b) :
    (∫ x in a..b, profile μ x) = (gamma G a - gamma G b)/2 := by
  have h₁ : Tendsto (fun R => ∫ x in a..b, sineTransform G R x) atTop
      (𝓝 (∫ x in a..b, profile μ x)) := by
    simp_rw [intervalIntegral.integral_of_le hab]
    refine tendsto_integral_filter_of_norm_le_const
      (.of_forall fun R => (sineTransform_continuous hc R).aestronglyMeasurable)
      ⟨110/π,?_⟩ (.of_forall (sineTransform_tendsto hμ))
    filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
    exact .of_forall fun x => by rw [Real.norm_eq_abs];exact sineTransform_bound hμ hR x
  have h₂ := ((cosine_tendsto hi a).sub (cosine_tendsto hi b)).div_const π
  rw [gamma_half he,gamma_half he]
  refine (tendsto_nhds_unique (h₁.congr' ?_) h₂).trans (by ring)
  exact (eventually_ge_atTop (0:ℝ)).mono fun _ hR => sine_integral hc hab hR

theorem profile_primitive (hc : Continuous G) (he : Function.Even G)
    (hi : Integrable G) (hμ : FrequencyLaw G μ) (a b : ℝ) :
    (∫ x in a..b, profile μ x) = (gamma G a - gamma G b)/2 := by
  rcases le_total a b with h|h
  · exact profile_primitive_le hc he hi hμ h
  rw [intervalIntegral.integral_symm,profile_primitive_le hc he hi hμ h]
  ring

lemma profile_interval (μ : ProbabilityMeasure ℝ) (a b : ℝ) :
    IntervalIntegrable (profile μ) volume a b :=
  ⟨Integrable.of_bound (profile_measurable μ).aestronglyMeasurable (110/π)
    (.of_forall fun _ => by rw [Real.norm_eq_abs];exact profile_bound μ _),
    Integrable.of_bound (profile_measurable μ).aestronglyMeasurable (110/π)
      (.of_forall fun _ => by rw [Real.norm_eq_abs];exact profile_bound μ _)⟩

theorem gamma_derivative (hc : Continuous G) (he : Function.Even G)
    (hi : Integrable G) (hμ : FrequencyLaw G μ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (gamma G) (-2 * profile μ x) x := by
  have hh := intervalIntegral.integral_hasDerivAt_right (profile_interval μ 0 x)
    (profile_measurable μ).stronglyMeasurable.stronglyMeasurableAtFilter
    (profile_continuousAt μ hx)
  have h : gamma G = fun b => gamma G 0 + -2 * ∫ y in (0:ℝ)..b, profile μ y := by
    ext b
    rw [profile_primitive hc he hi hμ]
    ring
  rw [h]
  exact (hh.const_mul (-2)).const_add _

theorem gamma_lipschitz (hc : Continuous G) (he : Function.Even G)
    (hi : Integrable G) (hμ : FrequencyLaw G μ) :
    LipschitzWith ⟨220/π,by positivity⟩ (gamma G) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  have h : ‖∫ x in a..b, profile μ x‖ ≤ 110/π * |b-a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun x _ => by
      rw [Real.norm_eq_abs]
      exact profile_bound μ x
  rw [profile_primitive hc he hi hμ,Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_sub_comm b] at h
  rw [Real.dist_eq,Real.dist_eq]
  change |gamma G a - gamma G b| ≤ 220/π * |a-b|
  exact ((div_le_iff₀ (by norm_num : (0:ℝ)<2)).mp h).trans_eq (by ring)

end Kpz.Profile.Step
