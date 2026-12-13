import Kpz.Profile.WaveVarianceRate
import Kpz.Profile.WaveFrequencyPair

/-!
# Variance as a moment of two frequencies

The limiting residual wave has cosine response equal to the square
of the original response. It therefore corresponds to the sum of two
independent frequencies. The same change of variables as for the
original profile identifies both integrals by moments of order two
thirds, so their normalization cancels from the variance fraction.
-/

noncomputable section

open Real Matrix MeasureTheory Filter Set
open scoped Topology ENNReal

namespace Kpz.Profile

open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G : ℝ → ℝ} {μ ν : ProbabilityMeasure ℝ}

namespace Nonlinear

/-- The fraction of the variance not captured by the initial one-site
charges, as a statistic of the limiting frequency law. -/
def fraction (μ : ProbabilityMeasure ℝ) : ℝ :=
  freqMoment (pairLaw μ) (2/3) / (2 * freqMoment μ (2/3))

lemma square_response (G : ℝ → ℝ) (p : ℝ) :
    response (combined (response G) G) p = response G p ^ 2 := by
  unfold response combined
  ring

lemma square_law (hμ : FrequencyLaw G μ) :
    FrequencyLaw (combined (response G) G) (pairLaw μ) := by
  intro t
  rw [show (pairLaw μ : Measure ℝ) = ((μ : Measure ℝ) ∗ μ) from rfl,charFun_conv,hμ,frequencyResponse,frequencyResponse,square_response,
      Complex.ofReal_pow,sq]

lemma pair_cosine_integrable (hμ : FrequencyLaw G μ)
    (hi : IntegrableOn (fun t => (1-(charFun (μ : Measure ℝ) t).re)*weight (2/3) t)
      (Ioi 0)) :
    IntegrableOn (fun t => (1-(charFun (pairLaw μ : Measure ℝ) t).re)*weight (2/3) t)
      (Ioi 0) := by
  let f (t : ℝ) := 1+(charFun (μ : Measure ℝ) t).re
  have hf : Continuous f := by unfold f;fun_prop
  have hb (t : ℝ) : ‖f t‖ ≤ 2 := by
    unfold f
    rw [Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (by linarith [abs_one (α := ℝ),Frequency.char_bound μ t])
  refine (hi.bdd_mul hf.aestronglyMeasurable (.of_forall hb)).congr (.of_forall fun t => ?_)
  dsimp only [f]
  rw [square_law hμ,hμ,Complex.ofReal_re,Complex.ofReal_re,frequencyResponse,frequencyResponse,
    square_response]
  ring

lemma wave_integral_moment (he : Function.Even G) (hμ : FrequencyLaw G μ)
    (hi : IntegrableOn (fun t => (1-(charFun (μ : Measure ℝ) t).re)*weight (2/3) t)
      (Ioi 0)) :
    (∫ p, G p) = (4/3 * momentNormalizer (2/3)) * freqMoment μ (2/3) := by
  have hm := (Frequency.cosine_moment (by norm_num) (by norm_num) hi).2
  unfold FrequencyLaw at hμ
  simp only [hμ,Complex.ofReal_re] at hm
  have hw := Frequency.moment_change G 1
  rw [mul_one] at hw
  rw [hw] at hm
  simp only [response,sub_sub_cancel] at hm
  rw [weight_cancel] at hm
  rw [half_integral he]
  linarith

lemma fraction_formula (h : StrongLimit q G) (hd : 2 ≤ d)
    (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (hμ : FrequencyLaw G μ) :
    0 < (∫ p, G p) ∧
    (∫ p, combined (response G) G p) = 2*fraction μ*∫ p, G p := by
  have he := h.even hd hH h0 ht
  have he' : Function.Even (combined (response G) G) := by
    intro p
    simp only [combined,response,neg_sq,he p]
  have hi := h.frequency_integrable hd hH h0 ht hμ (by norm_num : (0:ℝ) < 2/3) (by norm_num)
  have hp := h.frequency_moment_pos hd hH h0 ht hμ (by norm_num : (0:ℝ) < 2/3) (by norm_num)
  rw [wave_integral_moment he hμ hi,
    wave_integral_moment he' (square_law hμ) (pair_cosine_integrable hμ hi)]
  constructor
  · have := momentNormalizer_pos (by norm_num : (0:ℝ) < 2/3) (by norm_num)
    positivity
  rw [fraction]
  field_simp

end Nonlinear

open Nonlinear

theorem StrongLimit.residual_rate (h : StrongLimit q G) (hd : 2 ≤ d)
    (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (hμ : FrequencyLaw G μ) :
    ∃ A η : ℝ, 0 < A ∧ 0 < η ∧ ∀ᶠ t : ℝ in atTop,
      |‖Nt q t - projection d (Nt q t)‖^2 / ‖Nt q t‖^2 - fraction μ| ≤ A*t^(-η) := by
  obtain ⟨hi,he⟩ := fraction_formula h hd hH h0 ht hμ
  exact fraction_rate h hd hH h0 ht hi he

theorem StrongLimit.residual_limit (h : StrongLimit q G) (hd : 2 ≤ d)
    (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (hμ : FrequencyLaw G μ) :
    Tendsto (fun t => ‖Nt q t - projection d (Nt q t)‖^2 / ‖Nt q t‖^2)
      atTop (𝓝 (fraction μ)) := by
  obtain ⟨_,_,_,hη,he⟩ := h.residual_rate hd hH h0 ht hμ
  exact tendsto_of_power_rate hη he

end Kpz.Profile
