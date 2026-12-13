module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Complex.Basic

/-!
# A weighted second moment bound

The same random input may occur at every point of an average. A deterministic
integrable weight still allows a pointwise second moment estimate to pass
through that average, with the square of the total mass.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace Kpz.Profile.UniformColour.Certificate.Square.Contour

variable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    {μ : Measure Ω} [SFinite μ] {ν : Measure T} [SFinite ν]
    {w : T → ℂ} {C S : ℝ}

omit [SFinite ν] in
private lemma weighted_point {f : T → ℂ} (hw : Integrable w ν)
    (hc : 0 < C) (hb : (∫ t, ‖w t‖ ∂ν) ≤ C)
    (hf : AEStronglyMeasurable f ν)
    (hg : Integrable (fun t => ‖w t‖ * ‖f t‖^2) ν) :
    ‖∫ t, w t * f t ∂ν‖^2 ≤ C * ∫ t, ‖w t‖ * ‖f t‖^2 ∂ν := by
  let u := ‖∫ t, w t * f t ∂ν‖
  have hu : 0 ≤ u := norm_nonneg _
  have hi : Integrable (fun t => w t * f t) ν := by
    apply (hw.norm.add hg).mono' (hw.aestronglyMeasurable.mul hf)
    filter_upwards with t
    simp only [Pi.add_apply,Pi.mul_apply,norm_mul]
    nlinarith only [mul_nonneg (norm_nonneg (w t)) (sq_nonneg (‖f t‖-1/2)),
      norm_nonneg (w t)]
  have hj : (2*u*C)*u ≤ u^2*C + C^2 * ∫ t, ‖w t‖ * ‖f t‖^2 ∂ν := by
    refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm
      (fun t => w t * f t)) (by positivity : 0 ≤ 2*u*C)).trans ?_
    apply le_trans _ (add_le_add_left (mul_le_mul_of_nonneg_left hb
      (sq_nonneg u)) (C^2 * ∫ t, ‖w t‖ * ‖f t‖^2 ∂ν))
    rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
      ← integral_add (hw.norm.const_mul _) (hg.const_mul _)]
    apply integral_mono (hi.norm.const_mul _) ((hw.norm.const_mul _).add (hg.const_mul _))
    intro t
    simp only [Pi.add_apply,norm_mul]
    nlinarith only [mul_nonneg (norm_nonneg (w t)) (sq_nonneg (u-C*‖f t‖))]
  change u^2 ≤ _
  apply le_of_mul_le_mul_left _ hc
  linarith only [hj]

theorem weighted_mean (hw : Measurable w) (hiw : Integrable w ν)
    (hc : 0 < C) (hb : (∫ t, ‖w t‖ ∂ν) ≤ C) (F : Ω → T → ℂ)
    (hm : Measurable (Function.uncurry F))
    (hi : ∀ t, Integrable (fun p => ‖F p t‖^2) μ)
    (he : ∀ t, (∫ p, ‖F p t‖^2 ∂μ) ≤ S^2) :
    let g := fun p => ‖∫ t, w t * F p t ∂ν‖^2
    Integrable g μ ∧ (∫ p, g p ∂μ) ≤ (C * S)^2 := by
  let H (p : Ω) (t : T) := ‖w t‖ * ‖F p t‖^2
  have hp (p : Ω) (t : T) : 0 ≤ H p t := by unfold H; positivity
  have hmH : StronglyMeasurable (Function.uncurry H) :=
    ((hw.comp measurable_snd).norm.mul (hm.norm.pow_const 2)).stronglyMeasurable
  have hmB : StronglyMeasurable (fun p => ∫ t, w t * F p t ∂ν) :=
    ((hw.comp measurable_snd).mul hm).stronglyMeasurable.integral_prod_right'
  have hH (t : T) : Integrable (fun p => H p t) μ := (hi t).const_mul _
  have hB (t : T) : (∫ p, H p t ∂μ) ≤ ‖w t‖ * S^2 := by
    unfold H
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (he t) (norm_nonneg _)
  have hI : Integrable (Function.uncurry H) (μ.prod ν) := by
    refine (integrable_prod_iff' hmH.aestronglyMeasurable).mpr
      ⟨ae_of_all _ hH, (hiw.norm.mul_const (S^2)).mono'
        hmH.norm.integral_prod_left'.aestronglyMeasurable ?_⟩
    filter_upwards with t
    change ‖∫ p, ‖H p t‖ ∂μ‖ ≤ _
    simp only [Real.norm_of_nonneg (hp _ _),
      Real.norm_of_nonneg (integral_nonneg (fun p => hp p t))]
    exact hB t
  have hP : ∀ᵐ p ∂μ, ‖∫ t, w t * F p t ∂ν‖^2 ≤ C * ∫ t, H p t ∂ν := by
    filter_upwards [hI.prod_right_ae] with p h
    exact weighted_point hiw hc hb
      (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable h
  have hG : Integrable (fun p => ‖∫ t, w t * F p t ∂ν‖^2) μ := by
    refine (hI.integral_prod_left.const_mul C).mono'
      (hmB.norm.measurable.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hP] with p h
    simpa only [Real.norm_of_nonneg (sq_nonneg _), Function.uncurry] using h
  refine ⟨hG,(integral_mono_ae hG (hI.integral_prod_left.const_mul C) hP).trans ?_⟩
  simp only [Function.uncurry]
  rw [integral_const_mul,integral_integral_swap hI]
  apply le_trans (mul_le_mul_of_nonneg_left (integral_mono hI.integral_prod_right
    (hiw.norm.mul_const (S^2)) hB) hc.le)
  rw [integral_mul_const,mul_pow,pow_two C,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (sq_nonneg _)) hc.le

end Kpz.Profile.UniformColour.Certificate.Square.Contour
