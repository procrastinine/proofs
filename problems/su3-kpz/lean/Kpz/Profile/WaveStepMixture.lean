import Kpz.Profile.WaveStepAverage
import Kpz.Profile.WaveFrequencyLaw

/-!
# The kernel mixture and the truncated sine transform

The frequency characteristic function identifies each finite
truncation of the profile. Dilation by the two-thirds power of the
frequency commutes with truncation as long as the upper integration
limit is dilated as well. The identity also includes a possible atom
at zero frequency.
-/

noncomputable section

open Real Matrix MeasureTheory Filter Set FourierTransform
open scoped Topology ENNReal

namespace Kpz.Profile.Step

open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G : ℝ → ℝ} {μ : ProbabilityMeasure ℝ}

def sineTransform (G : ℝ → ℝ) (R x : ℝ) :=
  (∫ p in (0:ℝ)..R, sin (x*p) * (p * G p)) / π

private def mixedLoss (x ω p : ℝ) := carrier x p * (1 - cos (ω * p^(3/2:ℝ)))

private lemma loss_dilation (x ω : ℝ) {p : ℝ} (hp : 0 ≤ p) (hω : ω ≠ 0) :
    mixedLoss x ω p = radius ω *
      (carrier (x / radius ω) (radius ω * p) * (1 - cos ((radius ω*p)^(3/2:ℝ)))) := by
  have hr := radius_pos hω
  have hcos : cos (|ω| * p^(3/2:ℝ)) = cos (ω * p^(3/2:ℝ)) := by
    rw [← Real.cos_abs (ω*_ ),abs_mul,abs_of_nonneg (by positivity : 0 ≤ p^(3/2:ℝ))]
  rw [mixedLoss,Real.mul_rpow hr.le hp,radius_pow,hcos,carrier,carrier,
    show x/radius ω * (radius ω*p) = x*p by field_simp]
  field_simp

private lemma mixedLoss_eq (x ω R : ℝ) (hR : 0 ≤ R) :
    kernelPartial (radius ω*R) (x/radius ω) = ∫ p in (0:ℝ)..R, mixedLoss x ω p := by
  by_cases hω : ω = 0
  · simp [mixedLoss,hω,radius_zero,kernelPartial_zero]
  let f (p : ℝ) := carrier (x / radius ω) p * (1 - cos (p^(3/2:ℝ)))
  have hr := radius_pos hω
  have he : (∫ p in (0:ℝ)..R, mixedLoss x ω p) = ∫ p in (0:ℝ)..R, radius ω * f (radius ω*p) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hR]
    exact fun p hp => loss_dilation x ω hp.1 hω
  rw [he,intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left f hr.ne',
    mul_zero,smul_eq_mul,mul_inv_cancel_left₀ hr.ne']
  rfl

private lemma mixedLoss_integrable (μ : ProbabilityMeasure ℝ) (R x : ℝ) :
    Integrable (Function.uncurry (mixedLoss x)) ((μ : Measure ℝ).prod (volume.restrict (Ioc 0 R))) := by
  have hm : Continuous (Function.uncurry (mixedLoss x)) := by
    have hc : Continuous (fun y : ℝ × ℝ => carrier x y.2) :=
      carrier_continuous.comp (continuous_const.prodMk continuous_snd)
    exact hc.mul (by fun_prop (disch := norm_num))
  refine Integrable.of_bound hm.aestronglyMeasurable (|x| * 2) ?_
  filter_upwards with y
  dsimp only [Function.uncurry,mixedLoss]
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sub_nonneg.mpr (cos_le_one _))]
  exact mul_le_mul (carrier_abs _ _) (by linarith [Real.neg_one_le_cos (y.1*y.2^(3/2:ℝ))])
    (sub_nonneg.mpr (cos_le_one _)) (abs_nonneg _)

lemma frequency_loss (hμ : FrequencyLaw G μ) {p : ℝ} (hp : 0 ≤ p) :
    (∫ ω, 1-cos (ω * p^(3/2:ℝ)) ∂(μ : Measure ℝ)) = p^2 * G p := by
  rw [integral_sub (integrable_const _) (integrable_cos _),integral_cos_eq_re_charFun,
    hμ,Complex.ofReal_re,integral_const,probReal_univ,one_smul]
  exact frequencyResponse_power G hp

theorem partialProfile_eq (hμ : FrequencyLaw G μ) {R : ℝ} (hR : 0 ≤ R) (x : ℝ) :
    partialProfile μ R x = sineTransform G R x := by
  unfold partialProfile sineTransform
  simp_rw [fun ω => mixedLoss_eq x ω R hR,intervalIntegral.integral_of_le hR]
  rw [integral_integral_swap (mixedLoss_integrable μ R x)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun p hp => ?_
  unfold mixedLoss
  rw [integral_const_mul,frequency_loss hμ hp.1.le,carrier_eq x hp.1.ne']
  field_simp [hp.1.ne']

lemma sineTransform_bound (hμ : FrequencyLaw G μ) {R : ℝ} (hR : 0 ≤ R) (x : ℝ) :
    |sineTransform G R x| ≤ 110/π := by
  rw [← partialProfile_eq hμ hR]
  exact partialProfile_bound μ hR x

theorem sineTransform_tendsto (hμ : FrequencyLaw G μ) (x : ℝ) :
    Tendsto (fun R => sineTransform G R x) atTop (𝓝 (profile μ x)) :=
  (partialProfile_tendsto μ x).congr'
    ((eventually_ge_atTop (0:ℝ)).mono fun _ hR => partialProfile_eq hμ hR x)

end Kpz.Profile.Step
