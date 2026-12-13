import Kpz.Profile.WaveFrequencyFraction

/-!
# A uniform estimate for translated frequency moments

Translating a law multiplies its characteristic function by a phase.
For the symmetric frequency laws, its real part therefore changes by
a cosine factor. This gives an error uniform over all translation
parameters, even though the moments themselves need not be bounded
as the translation tends to infinity.
-/

noncomputable section
open Matrix Real MeasureTheory Filter Set
namespace Kpz.Profile
open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G : ℝ → ℝ} {μ ν : ProbabilityMeasure ℝ} {p : ℝ}

namespace Frequency

def shifted (μ : ProbabilityMeasure ℝ) (z : ℝ) := μ.map fun x => x-z

def translatedMoment (μ : ProbabilityMeasure ℝ) (p z : ℝ) := ∫ x, |x-z|^p ∂μ

lemma shifted_moment (μ : ProbabilityMeasure ℝ) (p z : ℝ) :
    freqMoment (shifted μ z) p = translatedMoment μ p z := by
  change (∫ x, |x|^p ∂(μ : Measure ℝ).map (fun x => x-z)) = _
  rw [integral_map (by fun_prop) (show Measurable fun x : ℝ => |x|^p from by
    fun_prop).aestronglyMeasurable]
  rfl

lemma shifted_characteristic (μ : ProbabilityMeasure ℝ) (z t : ℝ)
    (hs : (charFun (μ : Measure ℝ) t).im = 0) :
    (charFun (shifted μ z) t).re = (charFun (μ : Measure ℝ) t).re*Real.cos (t*z) := by
  change (charFun ((μ : Measure ℝ).map (fun x => x-z)) t).re = _
  simp only [sub_eq_add_neg,charFun_map_add_const,Complex.mul_re,hs,
    Complex.exp_ofReal_mul_I_re,zero_mul,neg_zero,add_zero]
  change (charFun (μ : Measure ℝ) t).re * Real.cos (t * -z) = _
  rw [mul_neg,Real.cos_neg]

lemma shifted_integrable (hp : 0 < p) (hp₂ : p < 2)
    (hi : IntegrableOn (fun t => (1-(charFun (μ : Measure ℝ) t).re)*weight p t) (Ioi 0))
    (hs : ∀ t : ℝ, (charFun (μ : Measure ℝ) t).im = 0) (z : ℝ) :
    IntegrableOn (fun t => (1-(charFun (shifted μ z) t).re)*weight p t) (Ioi 0) := by
  have ha := (fractionalKernel_dilate hp hp₂ z).1
  apply (hi.add ha).mono' (by unfold weight; fun_prop)
  refine ae_of_all _ fun t => ?_
  have hu := (le_abs_self _).trans (char_bound (shifted μ z) t)
  have hv := (le_abs_self _).trans (char_bound μ t)
  rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr hu) (weight_nonneg _ _)),
    shifted_characteristic μ z t (hs t)]
  simp only [Pi.add_apply,←add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (weight_nonneg _ _)
  linarith [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr (Real.cos_le_one (t*z)))]

end Frequency
open Frequency

theorem StrongLimit.frequency_translated_rate (H : StrongLimit q G)
    (hd : 2 ≤ d) (hq : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0) (hμ : FrequencyLaw G μ)
    (hp : 0 < p) (hp' : p < 4/3) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ k : ℝ, k ≠ 0 → ∀ z : ℝ,
      |translatedMoment (rescaledFrequency hq h₀ ht k) p z - translatedMoment μ p z| ≤
        C*|k|^η := by
  obtain ⟨c,C,hc,hC,he⟩ := H.frequency_rate hd hq h₀ ht
  let δ := min c ((4-3*p)/2)
  let a := (4-δ)/3
  have hδ : 0 < δ := lt_min hc (by linarith)
  have ha : p < a := by unfold a;linarith [show δ ≤ (4-3*p)/2 from min_le_right _ _]
  have ha' := hp.trans ha
  have hn := momentNormalizer_pos hp (by linarith)
  refine ⟨(C/(a-p)+2/p)/momentNormalizer p,(δ/2)*(p/a),
    by have := sub_pos.mpr ha;positivity,by positivity,?_⟩
  intro k hk z
  have hi := shifted_integrable hp (by linarith) (H.frequency_integrable hd hq h₀ ht hμ hp hp')
    (fun t => by rw [hμ,Complex.ofReal_im]) z
  rw [←shifted_moment,←shifted_moment,Real.rpow_mul (abs_nonneg k)]
  refine compare_moment (by have := abs_pos.mpr hk;positivity) hp ha (by linarith) hi ?_
  intro t ht'
  rw [shifted_characteristic _ _ _ (by rw [rescaledFrequency_charFun,Complex.ofReal_im]),
    shifted_characteristic _ _ _ (by rw [hμ,Complex.ofReal_im]),hμ,Complex.ofReal_re,
    ← sub_mul,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
    (he δ hδ (min_le_left _ _) k hk t ht')

end Kpz.Profile
