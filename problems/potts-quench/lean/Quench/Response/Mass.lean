module

public import Quench.Response.Stieltjes
public import Quench.Response.Resolvent

/-!
# Mass calibration on the positive axis

The derivative of the uniform calibration is a second-order resolvent.
Uniqueness for that resolvent is the same one used for the boost theorem,
applied to a measure on a single axis.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Topology Complex
open scoped NNReal

namespace Quench

variable {μ ν : Measure ℝ≥0} {s : ℝ}

def calibration (μ : Measure ℝ≥0) (s : ℝ) := ∫ a, (s + (a : ℝ))⁻¹ ∂μ

theorem stieltjes_real (μ : Measure ℝ≥0) (s : ℝ) :
    stieltjes μ s = ↑(calibration μ s) := by
  simp only [stieltjes, calibration, ← integral_complex_ofReal, res,
    Complex.ofReal_inv, Complex.ofReal_add]

theorem calibration_integrable (hμ : Integrable (fun a : ℝ≥0 => (1 + (a : ℝ))⁻¹) μ)
    (hs : 0 < s) : Integrable (fun a : ℝ≥0 => (s + (a : ℝ))⁻¹) μ := by
  have h := (mass_res_integrable (z := s) hμ hs).norm
  refine h.congr (Eventually.of_forall fun a => ?_)
  simp only [res, norm_inv, ← ofReal_add, norm_real, Real.norm_eq_abs,
    abs_of_pos (show 0 < s + (a : ℝ) by positivity)]

theorem calibration_deriv (hμ : Integrable (fun a : ℝ≥0 => (1 + (a : ℝ))⁻¹) μ)
    (hs : 0 < s) : HasDerivAt (calibration μ) (-slopeMass μ s) s := by
  let F (t : ℝ) (a : ℝ≥0) := (t + (a : ℝ))⁻¹
  let G (t : ℝ) (a : ℝ≥0) := -powerRes 0 t a
  have hder : ∀ᵐ a ∂μ, ∀ t ∈ Ioi (s/2), HasDerivAt (fun t => F t a) (G t a) t := by
    refine ae_of_all μ fun a t ht => ?_
    have hp : 0 < t := (half_pos hs).trans ht
    apply (((hasDerivAt_id' t).add_const (a : ℝ)).inv (by positivity)).congr_deriv
    simp only [G, powerRes, div_eq_mul_inv, inv_pow, zero_add, neg_mul, one_mul]
  let C := (1 + (s/2)⁻¹)^2
  have hb : ∀ᵐ a ∂μ, ∀ t ∈ Ioi (s/2), ‖G t a‖ ≤ C * powerRes 0 1 a := by
    refine ae_of_all μ fun a t ht => ?_
    dsimp only [G]
    have hp : 0 < t := (half_pos hs).trans ht
    rw [norm_neg, Real.norm_of_nonneg (powerRes_pos 0 hp a).le]
    exact powerRes_bound 0 (half_pos hs) (le_of_lt (show s / 2 < t from ht)) a
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (Ioi_mem_nhds (half_lt_self hs)) (Eventually.of_forall fun t =>
      (show Measurable (F t) from by unfold F; fun_prop).aestronglyMeasurable)
    (calibration_integrable hμ hs) (powerRes_measurable 0 s).aestronglyMeasurable.neg
    hb ((slopeMass_integrable hμ one_pos).const_mul C) hder
  unfold calibration
  simpa only [slopeMass, G, F, powerRes, integral_neg, zero_add] using h.2

theorem slopeMass_lower (hμ : Integrable (fun a : ℝ≥0 => (1 + (a : ℝ))⁻¹) μ)
    (hs : 0 < s) :
    calibration μ s - calibration μ (2*s) ≤ s * slopeMass μ s := by
  rw [calibration, calibration, ← integral_sub (calibration_integrable hμ hs)
    (calibration_integrable hμ (by positivity)), slopeMass, ← integral_const_mul]
  apply integral_mono ((calibration_integrable hμ hs).sub
    (calibration_integrable hμ (by positivity))) ((slopeMass_integrable hμ hs).const_mul _)
  intro a
  simp only [Pi.sub_apply]
  field_simp
  nlinarith

theorem calibration_antitone (hμ : Integrable (fun a : ℝ≥0 => (1 + (a : ℝ))⁻¹) μ)
    (hne : μ ≠ 0) : StrictAntiOn (calibration μ) (Ioi 0) := by
  intro s hs t ht hst
  have hp : 0 < s := hs
  have hq : 0 < t := ht
  rw [calibration, calibration, ← sub_pos, ← integral_sub (calibration_integrable hμ hp)
    (calibration_integrable hμ hq)]
  have ha (a : ℝ≥0) : 0 < (s + (a : ℝ))⁻¹ - (t + (a : ℝ))⁻¹ :=
    sub_pos.mpr (inv_strictAnti₀ (by positivity) (show s + (a : ℝ) < t + (a : ℝ) by linarith))
  rw [integral_pos_iff_support_of_nonneg (fun a => (ha a).le)
    ((calibration_integrable hμ hp).sub (calibration_integrable hμ hq))]
  have hu : Function.support (fun a : ℝ≥0 => (s + (a : ℝ))⁻¹ - (t + (a : ℝ))⁻¹) = univ :=
    eq_univ_iff_forall.mpr fun a => (ha a).ne'
  rw [hu]
  apply pos_iff_ne_zero.mpr
  intro h
  apply hne
  ext b _
  exact le_antisymm ((measure_mono (subset_univ b)).trans_eq h) bot_le

private def axis (a : ℝ≥0) : Cone := (a, 0)

private theorem axis_measurable : Measurable axis :=
  measurable_id.prodMk measurable_const

private theorem axis_integrable (hμ : Integrable (fun a : ℝ≥0 => (1 + (a : ℝ))⁻¹) μ) :
    Integrable weight (μ.map axis) := by
  rw [integrable_map_measure weight_measurable.aestronglyMeasurable
    axis_measurable.aemeasurable]
  simpa [Function.comp_def, axis, weight] using slopeMass_integrable hμ one_pos

private theorem axis_moment (μ : Measure ℝ≥0) (s t : ℝ) :
    resolventMoment (μ.map axis) 0 0 s t = slopeMass μ s * (t⁻¹)^2 := by
  rw [resolventMoment, integral_map axis_measurable.aemeasurable
    (product_measurable 0 0 s t).aestronglyMeasurable]
  simp only [axis, powerRes, Nat.zero_add, NNReal.coe_zero, add_zero, integral_mul_const, slopeMass]

theorem calibration_ext (hμ : Integrable (fun a : ℝ≥0 => (1 + (a : ℝ))⁻¹) μ)
    (hν : Integrable (fun a : ℝ≥0 => (1 + (a : ℝ))⁻¹) ν)
    (he : ∀ s : ℝ, 0 < s → calibration μ s = calibration ν s) : μ = ν := by
  have h : μ.map axis = ν.map axis := by
    refine reading_ext (axis_integrable hμ) (axis_integrable hν) fun s t hs _ => ?_
    have eq : calibration ν =ᶠ[𝓝 s] calibration μ :=
      by filter_upwards [Ioi_mem_nhds hs] with u hu using (he u hu).symm
    have hp := ((calibration_deriv hμ hs).congr_of_eventuallyEq eq).unique
      (calibration_deriv hν hs)
    rw [reading_real, reading_real, axis_moment, axis_moment, neg_inj.mp hp]
  have h' := congrArg (Measure.map Prod.fst) h
  rw [Measure.map_map measurable_fst axis_measurable,
    Measure.map_map measurable_fst axis_measurable] at h'
  exact (Measure.map_id (μ := μ)).symm.trans (h'.trans Measure.map_id)

end Quench
end
