import Kpz.Profile.WaveMomentumBase
import Kpz.Profile.WaveMomentumSingle
import Kpz.Profile.WaveUniformInterval
import Kpz.Profile.WaveUniformMoment

/-!
# The height and the joint distribution of momentum and frequency

At fixed momentum the signed frequency is a dilation of the limiting
frequency law. This image measure identifies the unit length norm and
the spatial variance, including all normalization factors.
-/

noncomputable section

open Real Set MeasureTheory
open scoped ENNReal

namespace Kpz.Profile.UniformColour.Certificate.Clock

open Kpz.Setting Kpz.Transport

variable {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω} {G : ℝ → ℝ}
  {μ : ProbabilityMeasure ℝ} {d h M ε : ℝ}

private lemma half_axis {g : ℝ → ℝ} (hi : IntegrableOn g (Ioi 0)) :
    Integrable (fun x => g |x|) := by
  have h : IntegrableOn (fun x => g |x|) (Ioi 0) :=
    hi.congr_fun (fun _ hx => by rw [abs_of_pos (show 0 < _ from hx)]) measurableSet_Ioi
  have h' : IntegrableOn (fun x => g |x|) (Iic 0) := by
    apply (integrableOn_Iic_iff_integrableOn_Iio).mpr
    simpa only [abs_neg,neg_Ioi,neg_zero] using h.comp_neg
  simpa using h'.union h

private lemma momentum_integral {g : ℝ → ℝ}
    (hi : IntegrableOn (fun k => g k * weight 1 k) (Ioi 0)) :
    Integrable (fun k => 2*g |k|) momentumMeasure ∧
    (∫ k, 2*g |k| ∂momentumMeasure) =
      (∫ k in Ioi 0, g k * weight 1 k) / momentNormalizer 1 := by
  have hm : Measurable (fun k => ENNReal.ofReal (weight 1 k / (2*π))) := by
    unfold weight
    fun_prop
  have hn (k : ℝ) : 0 ≤ weight 1 k / (2*π) := div_nonneg (weight_nonneg _ _) (by positivity)
  have hx (k : ℝ) : weight 1 k / (2*π) * (2*g |k|) = (g |k| * weight 1 |k|)/π := by
    simp only [weight,abs_abs]
    field_simp
  unfold momentumMeasure
  rw [integrable_withDensity_iff_integrable_smul' hm (by simp),
    integral_withDensity_eq_integral_toReal_smul hm (by simp)]
  simp only [smul_eq_mul,ENNReal.toReal_ofReal (hn _),hx]
  refine ⟨(half_axis hi).div_const _,?_⟩
  rw [integral_div,integral_comp_abs (f := fun k => g k * weight 1 k),
    Step.momentNormalizer_one]
  field_simp

private theorem JointImage.integrate (H : JointImage D μ) {F : ℝ × ℝ → ℝ} {g : ℝ → ℝ}
    (hm : Measurable F) (hn : ∀ z, 0 ≤ F z)
    (ha : ∀ k, Integrable (fun w => F (pairAt (k,w))) (μ : Measure ℝ) ∧
      (∫ w, F (pairAt (k,w)) ∂(μ : Measure ℝ)) = 2*g |k|)
    (hi : IntegrableOn (fun k => g k * weight 1 k) (Ioi 0)) :
    Integrable (fun y => F (D.p 0 y,D.ω y)) D.ν ∧
    (∫ y, F (D.p 0 y,D.ω y) ∂D.ν) =
      (∫ k in Ioi 0, g k * weight 1 k) / momentNormalizer 1 := by
  obtain ⟨ht,hs⟩ := momentum_integral hi
  have hF : Integrable (F ∘ pairAt) (momentumMeasure.prod (μ : Measure ℝ)) := by
    apply (integrable_prod_iff (hm.comp pairAt_measurable).aestronglyMeasurable).mpr
    refine ⟨.of_forall fun k => (ha k).1,ht.congr (.of_forall fun k => ?_)⟩
    simp only [Function.comp_apply,Real.norm_of_nonneg (hn _)]
    exact (ha k).2.symm
  let X := fun y => (D.p 0 y,D.ω y)
  have hX : Measurable X := (H.momentum _).prodMk H.velocity
  have he : D.ν.map X = _ := H.law
  constructor
  · change Integrable (F ∘ X) D.ν
    rw [← integrable_map_measure hm.aestronglyMeasurable hX.aemeasurable,he,
      integrable_map_measure hm.aestronglyMeasurable pairAt_measurable.aemeasurable]
    exact hF
  · change (∫ y, F (X y) ∂D.ν) = _
    rw [← integral_map hX.aemeasurable hm.aestronglyMeasurable,he,
      integral_map pairAt_measurable.aemeasurable hm.aestronglyMeasurable,← hs]
    change (∫ z, (F ∘ pairAt) z ∂momentumMeasure.prod (μ : Measure ℝ)) = _
    rw [integral_prod _ hF]
    exact integral_congr_ae (.of_forall fun k => (ha k).2)

theorem JointImage.unitCost (H : JointImage D μ) : UnitCost D := by
  let F := fun z : ℝ × ℝ => ‖phase 0-phase z.1‖^2
  let g := fun k : ℝ => 1-cos (k*1)
  have hm : Measurable F := by unfold F phase; fun_prop
  have ha (k : ℝ) :
      Integrable (fun w => F (pairAt (k,w))) (μ : Measure ℝ) ∧
      (∫ w, F (pairAt (k,w)) ∂(μ : Measure ℝ)) = 2*g |k| := by
    have hx : cos |k| = cos k := by
      rcases abs_cases k with ⟨h,_⟩|⟨h,_⟩ <;> simp [h]
    refine ⟨integrable_const (‖phase 0-phase (-k)‖^2),?_⟩
    simp only [F,pairAt,g,chord,integral_const,probReal_univ,one_smul,zero_sub,neg_neg,mul_one,hx]
    ring
  have hb := H.integrate (g := g) hm (fun z => sq_nonneg _) ha (incrementKernel_mass 1).1
  have he := hb.2
  change _ = (∫ k in Ioi 0, incrementKernel 1 k) / momentNormalizer 1 at he
  rw [(incrementKernel_mass 1).2,abs_one,one_mul,Step.momentNormalizer_one,
    div_self (by positivity)] at he
  simpa only [F,show phase 0 = 1 by simp [phase],UnitCost] using he

private lemma sin_mean (hμ : FrequencyLaw G μ) (t : ℝ) :
    Integrable (fun z => sin (z*t)) (μ : Measure ℝ) ∧
    (∫ z, sin (z*t) ∂(μ : Measure ℝ)) = 0 := by
  have hm : Measurable (fun z : ℝ => sin (z*t)) := by fun_prop
  refine ⟨(integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    (.of_forall fun z => by rw [Real.norm_eq_abs]; exact abs_sin_le_one _),?_⟩
  have hi := integral_map (μ := (μ : Measure ℝ))
    (show Measurable (fun z : ℝ => -z) by fun_prop).aemeasurable hm.aestronglyMeasurable
  rw [hμ.symmetric] at hi
  simp only [neg_mul,Real.sin_neg,integral_neg] at hi
  linarith

private def chordTest (x : ℝ) (z : ℝ × ℝ) := ‖phase (x*z.1) - phase z.2‖^2

private lemma average_chord (hμ : FrequencyLaw G μ) (he : Function.Even G) (x k : ℝ) :
    Integrable (fun w => chordTest x (pairAt (k,w))) (μ : Measure ℝ) ∧
    (∫ w, chordTest x (pairAt (k,w)) ∂(μ : Measure ℝ)) =
        2*(1-response G |k| * cos (|k| *x)) := by
  have h₀ (w : ℝ) : chordTest x (pairAt (k,w)) =
      2-2*(cos (x*(-k))*cos (w*time k) + sin (x*(-k))*sin (w*time k)) := by
    simp only [chordTest,pairAt,chord,Real.cos_sub]
  have h₁ := (integrable_cos (μ := (μ : Measure ℝ)) (time k)).const_mul (cos (x*(-k)))
  obtain ⟨hs,hs'⟩ := sin_mean hμ (time k)
  have h₂ := hs.const_mul (sin (x*(-k)))
  have hi : Integrable (fun w => cos (x*(-k))*cos (w*time k) + sin (x*(-k))*sin (w*time k))
      (μ : Measure ℝ) := h₁.add h₂
  have hx : cos (x*(-k)) = cos (|k| *x) := by
    rw [mul_neg,Real.cos_neg,mul_comm]
    rcases abs_cases k with ⟨h,_⟩|⟨h,_⟩ <;> simp [h]
  have ht : time |k| = time k := by simp [time]
  simp_rw [h₀]
  refine ⟨(integrable_const _).sub (hi.const_mul _),?_⟩
  rw [integral_sub (integrable_const _) (hi.const_mul _),integral_const,probReal_univ,
    one_smul,integral_const_mul,integral_add h₁ h₂,integral_const_mul,integral_const_mul,
    hs',hx,response_cosine he hμ |k|,ht]
  ring

theorem JointImage.height (H : JointImage D μ) (hμ : FrequencyLaw G μ)
    (he : Function.Even G) (hi : Integrable G) (x : ℝ) :
    MemLp (D.space x-D.velocity) 2 D.ν ∧ D.limitNorm x ^ 2 = Step.variance G x := by
  have hm : Measurable (chordTest x) := by unfold chordTest phase; fun_prop
  obtain ⟨hint,hv⟩ := Step.primitive_variance he hi x
  obtain ⟨h₁,h₂⟩ := H.integrate (g := fun k => 1-response G k * cos (k*x)) hm
    (fun _ => sq_nonneg _) (average_chord hμ he x) hint
  have hm' : Measurable (D.space x-D.velocity) := by
    have hp := H.momentum 0
    have ht := H.velocity
    unfold Cut.space Cut.velocity phase
    fun_prop
  have hl := (memLp_two_iff_integrable_sq_norm hm'.aestronglyMeasurable).mpr h₁
  refine ⟨hl,?_⟩
  rw [Cut.limitNorm,second_norm hl,hv]
  exact h₂

theorem JointImage.finite (H : JointImage D μ) (hs : ScaleLaw D) (hμ : FrequencyLaw G μ)
    (he : Function.Even G) (hi : Integrable G) : D.Finite := by
  exact ⟨fun x => (H.height hμ he hi x).1,
    fun h _ _ x => shifted_memLp H.momentum hs H.unitCost h x⟩

lemma JointImage.height_abs (H : JointImage D μ) (hμ : FrequencyLaw G μ)
    (he : Function.Even G) (hi : Integrable G) (x : ℝ) :
    D.limitNorm |x| ^ 2 = Step.variance G x := by
  rw [(H.height hμ he hi _).2]
  rcases abs_cases x with ⟨h,_⟩|⟨h,_⟩
  · rw [h]
  rw [h,Step.variance_even]

theorem JointImage.tolerance (H : JointImage D μ) (hs : ScaleLaw D)
    (hp : Data D d) (hd : 2 ≤ d) (hμ : FrequencyLaw G μ) (he : Function.Even G)
    (hi : Integrable G) (hε : 0 < ε) (hu : ε ≤ 1) :
    (⨆ x : ℝ, |finiteHeight D (stepSize d ε) x - Step.variance G x|) < ε := by
  have hf := H.finite hs hμ he hi
  simp_rw [← H.height_abs hμ he hi]
  exact hp.height_tolerance hf H.momentum hs H.unitCost hd hε hu

theorem JointImage.four (H : JointImage D μ) (hs : ScaleLaw D)
    (hp : Data D d) (hd : 2 ≤ d) (h₄ : d ≤ 4) (hμ : FrequencyLaw G μ)
    (he : Function.Even G) (hi : Integrable G) :
    (⨆ x : ℝ, |finiteHeight D (5/(10^36*d)) x - Step.variance G x|) < 1/10^6 := by
  have hf := H.finite hs hμ he hi
  simp_rw [← H.height_abs hμ he hi]
  exact hp.height_four hf H.momentum hs H.unitCost hd h₄

end Kpz.Profile.UniformColour.Certificate.Clock
