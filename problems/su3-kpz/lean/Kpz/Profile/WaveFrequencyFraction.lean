import Kpz.Profile.WaveFrequencyPower
import Kpz.Profile.WaveFrequencyMoment
import Kpz.Profile.WaveFrequencyRate

/-!
# Absolute moments below the critical order

Convergence of the characteristic functions with the power error in
the time variable implies convergence of every absolute moment of
smaller order. For the rescaled frequency distribution the power may
be chosen arbitrarily close to four thirds.
-/

noncomputable section

open Real Matrix MeasureTheory Filter Set
open scoped Topology ENNReal

namespace Kpz.Profile

open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G : ℝ → ℝ} {μ ν : ProbabilityMeasure ℝ}

namespace Frequency

lemma char_bound (μ : ProbabilityMeasure ℝ) (t : ℝ) :
    |(charFun (μ : Measure ℝ) t).re| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (norm_charFun_le_one _)

lemma compare_moment {A h a p : ℝ} (hh : 0 < h)
    (hp : 0 < p) (ha : p < a) (hp₂ : p < 2)
    (hi : IntegrableOn (fun t => (1-(charFun (μ : Measure ℝ) t).re)*weight p t) (Ioi 0))
    (hs : ∀ t, 0 < t → |(charFun (ν : Measure ℝ) t).re - (charFun (μ : Measure ℝ) t).re|
      ≤ A*h*t^a) :
    |freqMoment ν p - freqMoment μ p| ≤
      ((A / (a-p) + 2 / p) / momentNormalizer p) * h^(p/a) := by
  obtain ⟨he,he'⟩ := weighted_rate (by fun_prop) hh hp ha hs
    (B := 2) (fun t _ => (abs_sub _ _).trans (by linarith [char_bound ν t,char_bound μ t]))
  have hj : IntegrableOn (fun t => (1-(charFun (ν : Measure ℝ) t).re)*weight p t) (Ioi 0) := by
    refine (hi.sub he).congr (ae_of_all _ fun t => ?_)
    simp only [Pi.sub_apply]
    ring
  have hn := momentNormalizer_pos hp hp₂
  rw [← abs_sub_comm,div_mul_eq_mul_div₀,le_div_iff₀ hn,
    ← abs_of_pos hn,← abs_mul,mul_comm, mul_sub,
    ← (cosine_moment hp hp₂ hi).2,← (cosine_moment hp hp₂ hj).2,← integral_sub hi hj]
  refine le_trans (le_of_eq ?_) he'
  congr 1
  exact integral_congr_ae (ae_of_all _ fun t => by ring)

lemma moment_scale (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (k p : ℝ) :
    freqMoment (rescaledFrequency hH h0 ht k) p = freqMoment (Sk q k) p / |k|^(3*p/2) := by
  let s := |k|^(3/2:ℝ)
  have hs : 0 ≤ s := by unfold s; positivity
  change (∫ y, |y|^p ∂(Sk q k).map (s⁻¹ * ·)) = _
  rw [integral_map (by fun_prop)
    (show Measurable fun x : ℝ => |x|^p from by fun_prop).aestronglyMeasurable]
  simp_rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hs),
    Real.mul_rpow (inv_nonneg.mpr hs) (abs_nonneg _),integral_const_mul]
  rw [Real.inv_rpow hs,← div_eq_inv_mul]
  unfold s
  rw [← Real.rpow_mul (abs_nonneg k),show 3/2*p = 3*p/2 by ring]
  rfl

end Frequency

open Frequency

theorem StrongLimit.frequency_integrable (h : StrongLimit q G) (hd : 2 ≤ d)
    (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    (hμ : FrequencyLaw G μ) {p : ℝ} (hp : 0 < p) (hp' : p < 4/3) :
    IntegrableOn (fun t => (1-(charFun (μ : Measure ℝ) t).re)*weight p t) (Ioi 0) := by
  obtain ⟨A,_,hg⟩ := h.bounded hd hH h0 ht
  refine (weighted_power (f := fun t => 1-(charFun (μ : Measure ℝ) t).re)
    (by fun_prop) zero_lt_one hp hp' (A := A) (B := 2) ?_ ?_).1
  · intro t ht
    rw [abs_of_nonneg (sub_nonneg.mpr (le_trans (le_abs_self _) (char_bound μ t))),
      hμ,Complex.ofReal_re]
    simpa only [abs_of_pos ht] using frequencyResponse_le hg t
  exact fun t _ => (abs_sub _ _).trans (by linarith [char_bound μ t,abs_one (α := ℝ)])

theorem StrongLimit.frequency_moment (h : StrongLimit q G) (hd : 2 ≤ d)
    (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    (hμ : FrequencyLaw G μ) {p : ℝ} (hp : 0 < p) (hp' : p < 4/3) :
    Integrable (fun x => |x|^p) (μ : Measure ℝ) ∧
    (∫ t in Ioi 0, (1-frequencyResponse G t)*weight p t) =
      momentNormalizer p * freqMoment μ p := by
  have he := cosine_moment hp (by linarith) (h.frequency_integrable hd hH h0 ht hμ hp hp')
  unfold FrequencyLaw at hμ
  simpa only [hμ,Complex.ofReal_re] using he

theorem StrongLimit.frequency_moment_rate (h : StrongLimit q G) (hd : 2 ≤ d)
    (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    (hμ : FrequencyLaw G μ) {p : ℝ} (hp : 0 < p) (hp' : p < 4/3) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ k : ℝ, k ≠ 0 →
      |freqMoment (Sk q k) p / |k|^(3*p/2) - freqMoment μ p| ≤ C*|k|^η := by
  obtain ⟨c,C,hc,hC,he⟩ := h.frequency_rate hd hH h0 ht
  let δ := min c ((4-3*p)/2)
  let a := (4-δ)/3
  have hδ : 0 < δ := lt_min hc (by linarith)
  have ha : p < a := by unfold a; linarith [show δ ≤ (4-3*p)/2 from min_le_right _ _]
  have ha' := hp.trans ha
  have hn := momentNormalizer_pos hp (by linarith)
  refine ⟨(C / (a-p) + 2 / p) / momentNormalizer p,(δ/2)*(p/a),
    by have := sub_pos.mpr ha; positivity,by positivity,?_⟩
  intro k hk
  rw [← moment_scale hH h0 ht, Real.rpow_mul (abs_nonneg k)]
  refine compare_moment (by have := abs_pos.mpr hk; positivity) hp ha (by linarith)
    (h.frequency_integrable hd hH h0 ht hμ hp hp') fun t ht' => ?_
  rw [hμ,Complex.ofReal_re]
  exact he δ hδ (min_le_left _ _) k hk t ht'

end Kpz.Profile
