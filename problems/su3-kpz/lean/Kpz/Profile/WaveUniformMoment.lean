import Kpz.Profile.WaveUniformMeasure
import Kpz.Profile.WaveMomentumTime

/-!
# A moment and a modulus uniform in colour

The total mass of the current quotient controls the two-thirds moment
of the frequency law by the fractional cosine identity. In particular,
pointwise convergence of the covariance implies convergence of that
moment. We obtain a common modulus for the response in the variable
`|p|^(3/2)` and use it to recover values from local integrals.
-/

noncomputable section

open Real Set Filter MeasureTheory FourierTransform
open scoped Topology ENNReal

namespace Kpz.Profile.UniformColour

open Kpz.Setting Kpz.Transport
variable {g : ℝ → ℝ} {G : ℕ → ℝ → ℝ} {μ : ProbabilityMeasure ℝ}
  {P : ℕ → ProbabilityMeasure ℝ}

lemma Quotient.fractional (hg : Quotient g) (hμ : FrequencyLaw g μ) :
    Integrable (fun x => |x|^(2/3:ℝ)) (μ : Measure ℝ) ∧
      (∫ p, g p) = (4/3 * momentNormalizer (2/3)) * freqMoment μ (2/3) := by
  have hi : IntegrableOn (fun t => (1-(charFun (μ : Measure ℝ) t).re)*weight (2/3) t)
      (Ioi 0) := by
    by_contra hh
    have hz := integral_undef hh
    unfold FrequencyLaw at hμ
    have hw := Frequency.moment_change g 1
    rw [mul_one] at hw
    simp only [hμ,Complex.ofReal_re] at hz
    rw [hw] at hz
    simp only [response,sub_sub_cancel] at hz
    rw [Nonlinear.weight_cancel] at hz
    have he := hg.positive
    rw [Nonlinear.half_integral hg.even] at he
    linarith
  exact ⟨(Frequency.cosine_moment (by norm_num) (by norm_num) hi).1,
    Nonlinear.wave_integral_moment hg.even hμ hi⟩

theorem moment_mass_limit
    (hG : ∀ᶠ d in atTop, Quotient (G d) ∧ FrequencyLaw (G d) (P d))
    (h : ∀ x, Tendsto (fun d => gamma (G d) x) atTop (𝓝 (gamma g x))) :
    Tendsto (fun d => freqMoment (P d) (2/3)) atTop
      (𝓝 ((∫ p, g p) / (4/3 * momentNormalizer (2/3)))) := by
  have ht := (mass_limit h).div_const (4/3 * momentNormalizer (2/3))
  have hn := momentNormalizer_pos (by norm_num : (0:ℝ) < 2/3) (by norm_num)
  have hc : (4/3 * momentNormalizer (2/3)) ≠ 0 := by positivity
  refine ht.congr' ?_
  filter_upwards [hG] with d hd
  rw [(hd.1.fractional hd.2).2,mul_div_cancel_left₀ _ hc]

theorem moment_limit (hg : Quotient g) (hμ : FrequencyLaw g μ)
    (hG : ∀ᶠ d in atTop, Quotient (G d) ∧ FrequencyLaw (G d) (P d))
    (h : ∀ x, Tendsto (fun d => gamma (G d) x) atTop (𝓝 (gamma g x))) :
    Tendsto (fun d => freqMoment (P d) (2/3)) atTop (𝓝 (freqMoment μ (2/3))) := by
  have ht := moment_mass_limit hG h
  have hn := momentNormalizer_pos (by norm_num : (0:ℝ) < 2/3) (by norm_num)
  rwa [(hg.fractional hμ).2, mul_div_cancel_left₀ _ (by positivity)] at ht

lemma response_cosine (he : Function.Even g) (hμ : FrequencyLaw g μ) (p : ℝ) :
    response g p = ∫ x, cos (x*time p) ∂(μ : Measure ℝ) := by
  rw [integral_cos_eq_re_charFun,hμ,Complex.ofReal_re]
  have hv := frequencyResponse_power g (abs_nonneg p)
  rw [sq_abs] at hv
  have hx : g |p| = g p := by
    rcases abs_cases p with ⟨h,_⟩|⟨h,_⟩
    · rw [h]
    rw [h,he]
  rw [hx] at hv
  unfold time response
  linarith

lemma response_abs (he : Function.Even g) (hμ : FrequencyLaw g μ) (p : ℝ) :
    |response g p| ≤ 1 := by
  rw [response_cosine he hμ,integral_cos_eq_re_charFun]
  exact Frequency.char_bound μ _

lemma continuous_response (he : Function.Even g) (hμ : FrequencyLaw g μ) :
    Continuous (response g) := by
  have he' : response g = fun p => (charFun (μ : Measure ℝ) (time p)).re := by
    funext p
    rw [response_cosine he hμ,integral_cos_eq_re_charFun]
  rw [he']
  exact Complex.continuous_re.comp ((by fun_prop : Continuous (charFun (μ : Measure ℝ))).comp
    time_continuous)

lemma cosine_modulus (x y : ℝ) : |cos x - cos y| ≤ 2*|x-y|^(2/3:ℝ) := by
  by_cases h : x=y
  · subst y
    rw [sub_self,abs_zero]
    positivity
  rcases le_total |x-y| 1 with hl|hl
  · have hh := Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr (sub_ne_zero.mpr h))
      hl (by norm_num : (2/3:ℝ) ≤ 1)
    rw [Real.rpow_one] at hh
    linarith [Real.abs_cos_sub_cos_le x y,abs_nonneg (x-y)]
  have he := Real.one_le_rpow hl (by norm_num : (0:ℝ) ≤ 2/3)
  exact (abs_sub _ _).trans (by linarith [abs_cos_le_one x,abs_cos_le_one y])

theorem response_modulus (hg : Quotient g) (hμ : FrequencyLaw g μ) (p q : ℝ) :
    |response g p-response g q| ≤ 2*freqMoment μ (2/3)*|time p-time q|^(2/3:ℝ) := by
  have hi := (hg.fractional hμ).1
  rw [response_cosine hg.even hμ,response_cosine hg.even hμ,
    ← integral_sub (integrable_cos _) (integrable_cos _),← Real.norm_eq_abs]
  have hu := (hi.const_mul 2).mul_const (|time p-time q|^(2/3:ℝ))
  have he := norm_integral_le_of_norm_le (f := fun x => cos (x*time p)-cos (x*time q)) hu
  rw [freqMoment,← integral_const_mul,← integral_mul_const]
  apply he
  filter_upwards with x
  rw [Real.norm_eq_abs]
  refine (cosine_modulus _ _).trans_eq ?_
  rw [← mul_sub,abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _),mul_assoc]

end Kpz.Profile.UniformColour
