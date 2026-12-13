import Kpz.Profile.WaveFrequencyFraction

/-!
# The spatial coefficients as absolute frequency moments

Changing variables in the cosine formula expresses the signed
spatial coefficient of order ℓ as a positive multiple of the absolute
frequency moment of order 2ℓ/3. Each frequency moment below order
four thirds is consequently strictly positive.
-/

noncomputable section

open Real Matrix MeasureTheory Filter Set
open scoped Topology ENNReal

namespace Kpz.Profile

open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G : ℝ → ℝ} {μ ν : ProbabilityMeasure ℝ}

namespace Frequency

lemma weight_change {x : ℝ} (hx : 0 < x) (ℓ : ℝ) :
    x^((3:ℝ)/2-1) * weight (2*ℓ/3) (x^(3/2:ℝ)) = weight ℓ x := by
  rw [weight,weight,abs_of_pos hx,abs_of_pos (by positivity : 0 < x^(3/2:ℝ)),
    ← Real.rpow_mul hx.le,← Real.rpow_add hx]
  congr 1
  ring

lemma moment_change (G : ℝ → ℝ) (ℓ : ℝ) :
    (∫ t in Ioi 0, (1-frequencyResponse G t)*weight (2*ℓ/3) t) =
      (3/2:ℝ) * ∫ x in Ioi 0, (1-response G x)*weight ℓ x := by
  rw [← integral_comp_rpow_Ioi_of_pos (by norm_num : (0:ℝ) < 3/2),← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx' : 0 < x := hx
  rw [smul_eq_mul,frequencyResponse_power G hx'.le, response,sub_sub_cancel,
    ← weight_change hx' ℓ]
  ring

end Frequency

theorem StrongLimit.momentCoefficient_frequency (h : StrongLimit q G) (hd : 2 ≤ d)
    (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    (hμ : FrequencyLaw G μ) {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ' : ℓ < 2) :
    momentCoefficient G ℓ = (2*momentNormalizer (2*ℓ/3)/(3*momentNormalizer ℓ)) *
      freqMoment μ (2*ℓ/3) := by
  have hm := (h.frequency_moment hd hH h0 ht hμ (by positivity : 0 < 2*ℓ/3)
    (by linarith)).2
  rw [Frequency.moment_change] at hm
  unfold momentCoefficient
  have hn := momentNormalizer_pos hℓ hℓ'
  field_simp
  linarith

theorem StrongLimit.frequency_moment_pos (h : StrongLimit q G) (hd : 2 ≤ d)
    (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    (hμ : FrequencyLaw G μ) {p : ℝ} (hp : 0 < p) (hp' : p < 4/3) :
    0 < freqMoment μ p := by
  let ℓ := 3*p/2
  have hℓ : 0 < ℓ := by unfold ℓ; positivity
  have hℓ' : ℓ < 2 := by unfold ℓ; linarith
  have hm := h.momentCoefficient_pos hd hH h0 ht hℓ hℓ'
  rw [h.momentCoefficient_frequency hd hH h0 ht hμ hℓ hℓ',
    show 2*ℓ/3 = p by unfold ℓ; ring] at hm
  have hn := momentNormalizer_pos hℓ hℓ'
  have hn' := momentNormalizer_pos hp (by linarith)
  exact pos_of_mul_pos_right hm (by positivity)

end Kpz.Profile
