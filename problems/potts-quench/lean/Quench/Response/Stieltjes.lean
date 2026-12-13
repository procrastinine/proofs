module

public import Quench.Response.Cone
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Stable inversion of a positive Stieltjes transform

A single rotation, independent of the mass, controls every term of a
divided difference. This gives a quantitative inverse on bounded parts of
the open right half-plane, including measures of infinite total mass.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory Topology Complex
open scoped NNReal

namespace Quench

def stieltjes (μ : Measure ℝ≥0) (z : ℂ) := ∫ a, res z a ∂μ

def slopeMass (μ : Measure ℝ≥0) (R : ℝ) := ∫ a, (R + (a : ℝ))⁻¹ ^ 2 ∂μ

variable {μ : Measure ℝ≥0} {z w : ℂ} {d R : ℝ}

theorem right_ne {z : ℂ} (hz : 0 < z.re) : z ≠ 0 :=
  norm_pos_iff.mp (hz.trans_le (re_le_norm _))

theorem mass_res_integrable (hμ : Integrable (fun a : ℝ≥0 => (1 + (a : ℝ))⁻¹) μ)
    (hz : 0 < z.re) : Integrable (res z) μ := by
  refine (hμ.const_mul (1 + ‖z‖⁻¹)).mono' ?_ ?_
  · unfold res
    exact (by fun_prop : Measurable (fun a : ℝ≥0 => (z + ↑(a : ℝ))⁻¹)).aestronglyMeasurable
  · exact Eventually.of_forall (res_bound hz.le (right_ne hz))

theorem res_product_integrable (hμ : Integrable (fun a : ℝ≥0 => (1 + (a : ℝ))⁻¹) μ)
    (hz : 0 < z.re) (hw : 0 < w.re) :
    Integrable (fun a => res z a * res w a) μ :=
  (mass_res_integrable hμ hz).mul_bdd (mass_res_integrable hμ hw).aestronglyMeasurable
    (Eventually.of_forall (res_small hw.le (right_ne hw)))

theorem slopeMass_integrable (hμ : Integrable (fun a : ℝ≥0 => (1 + (a : ℝ))⁻¹) μ)
    (hR : 0 < R) : Integrable (fun a : ℝ≥0 => (R + (a : ℝ))⁻¹ ^ 2) μ := by
  have hp : 0 < (R : ℂ).re := hR
  have h := (res_product_integrable hμ hp hp).norm
  refine h.congr (Eventually.of_forall fun a => ?_)
  simp only [res, norm_mul, norm_inv, ← ofReal_add, norm_real, Real.norm_eq_abs,
    abs_of_pos (show 0 < R + (a : ℝ) by positivity), sq]

theorem slopeMass_pos (hμ : Integrable (fun a : ℝ≥0 => (1 + (a : ℝ))⁻¹) μ)
    (hne : μ ≠ 0) (hR : 0 < R) : 0 < slopeMass μ R := by
  have hp (a : ℝ≥0) : 0 < (R + (a : ℝ))⁻¹ ^ 2 := by positivity
  unfold slopeMass
  rw [integral_pos_iff_support_of_nonneg (fun a => (hp a).le) (slopeMass_integrable hμ hR)]
  have hs : Function.support (fun a : ℝ≥0 => (R + (a : ℝ))⁻¹ ^ 2) = univ :=
    eq_univ_iff_forall.mpr fun a => (hp a).ne'
  rw [hs]
  apply pos_iff_ne_zero.mpr
  intro h
  apply hne
  ext t _
  exact le_antisymm ((measure_mono (subset_univ t)).trans_eq h) bot_le

theorem stieltjes_difference (hμ : Integrable (fun a : ℝ≥0 => (1 + (a : ℝ))⁻¹) μ)
    (hz : 0 < z.re) (hw : 0 < w.re) :
    stieltjes μ z - stieltjes μ w = (w-z) * ∫ a, res z a * res w a ∂μ := by
  rw [stieltjes, stieltjes, ← integral_sub (mass_res_integrable hμ hz)
    (mass_res_integrable hμ hw), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  have ha := denom_ne_zero hz.le (right_ne hz) a
  have hb := denom_ne_zero hw.le (right_ne hw) a
  unfold res
  field_simp
  ring

private def tilt (d : ℝ) (z w : ℂ) : ℂ :=
  if 0 ≤ z.im * w.im then (d : ℂ) + (z.im : ℂ) * I else (d : ℂ)

private theorem tilt_norm (hd : 0 < d) (hR : ‖z‖ ≤ R) :
    ‖tilt d z w‖ ≤ d + R := by
  unfold tilt
  split
  · refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hd]
    exact add_le_add le_rfl ((abs_im_le_norm _).trans hR)
  · rw [norm_real, Real.norm_eq_abs, abs_of_pos hd]
    exact le_add_of_nonneg_right ((norm_nonneg _).trans hR)

private theorem tilt_numerator (hd : 0 < d) (hz : d ≤ z.re) (hw : d ≤ w.re)
    (a : ℝ≥0) :
    d * (d + (a : ℝ))^2 ≤
    (tilt d z w).re * ((z + ↑(a : ℝ)) * (w + ↑(a : ℝ))).re +
    (tilt d z w).im * ((z + ↑(a : ℝ)) * (w + ↑(a : ℝ))).im := by
  have h0 : d * (d + (a : ℝ))^2 ≤ d * ((z.re + a) * (w.re + a)) := by
    rw [sq]
    gcongr
    exact add_nonneg (hd.le.trans hz) a.coe_nonneg
  refine h0.trans ?_
  unfold tilt
  split <;> rename_i h <;>
    simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one,
      mul_zero, add_zero, zero_mul, sub_zero, zero_add]
  · have ha : d ≤ z.re + (a : ℝ) := hz.trans (le_add_of_nonneg_right a.coe_nonneg)
    have hb : 0 ≤ w.re + (a : ℝ) := add_nonneg (hd.le.trans hw) a.coe_nonneg
    nlinarith only [mul_le_mul_of_nonneg_right ha h, mul_nonneg (sq_nonneg z.im) hb]
  · linarith only [mul_nonpos_of_nonneg_of_nonpos hd.le (not_le.mp h).le]

private theorem tilt_bound (hd : 0 < d) (hz : d ≤ z.re) (hw : d ≤ w.re)
    (hR : ‖z‖ ≤ R) (hS : ‖w‖ ≤ R) (a : ℝ≥0) :
    (d ^ 3 / R ^ 2) * (R + (a : ℝ))⁻¹ ^ 2 ≤
      (tilt d z w * (res z a * res w a)).re := by
  have hdR := hz.trans ((re_le_norm _).trans hR)
  have hp := hd.trans_le hdR
  have ha := denom_ne_zero (hd.le.trans hz) (right_ne (hd.trans_le hz)) a
  have hb := denom_ne_zero (hd.le.trans hw) (right_ne (hd.trans_le hw)) a
  have h (u : ℂ) (hu : ‖u‖ ≤ R) : ‖u + ↑(a : ℝ)‖ ≤ R + (a : ℝ) := by
    apply (norm_add_le _ _).trans
    rw [norm_real, Real.norm_eq_abs, abs_of_nonneg a.coe_nonneg]
    exact add_le_add hu le_rfl
  have he : 0 < normSq ((z + ↑(a : ℝ)) * (w + ↑(a : ℝ))) :=
    normSq_pos.mpr (mul_ne_zero ha hb)
  have hk : normSq ((z + ↑(a : ℝ)) * (w + ↑(a : ℝ))) ≤ ((R + (a : ℝ))^2)^2 := by
    rw [normSq_eq_norm_sq, norm_mul, pow_two (R + (a : ℝ))]
    gcongr
    · exact h z hR
    · exact h w hS
  have hu : d * (R + (a : ℝ)) ≤ R * (d + (a : ℝ)) := by
    nlinarith [mul_le_mul_of_nonneg_right hdR a.coe_nonneg]
  rw [res, res, ← mul_inv, ← div_eq_mul_inv, div_re, ← add_div]
  have he' := tilt_numerator hd hz hw a
  refine le_trans ?_ (div_le_div₀ (le_trans (by positivity) he') he' he hk)
  have hh := pow_le_pow_left₀ (by positivity) hu 2
  field_simp
  nlinarith only [hh]

/-- A lower bound for the divided difference, uniform on a truncated right half-plane. -/
theorem divided_difference_bound (hμ : Integrable (fun a : ℝ≥0 => (1 + (a : ℝ))⁻¹) μ)
    (hd : 0 < d) (hz : d ≤ z.re) (hw : d ≤ w.re) (hR : ‖z‖ ≤ R) (hS : ‖w‖ ≤ R) :
    d^3 / R^2 * slopeMass μ R ≤ (d+R) * ‖∫ a, res z a * res w a ∂μ‖ := by
  have hp := (hd.trans_le hz).trans_le ((re_le_norm _).trans hR)
  have hi := (res_product_integrable hμ (hd.trans_le hz) (hd.trans_le hw)).const_mul (tilt d z w)
  have hs := (slopeMass_integrable hμ hp).const_mul (d^3 / R^2)
  have hu := integral_mono hs hi.re (fun a => tilt_bound hd hz hw hR hS a)
  rw [integral_const_mul, integral_re hi, integral_const_mul] at hu
  refine hu.trans ((re_le_norm _).trans ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (tilt_norm hd hR) (norm_nonneg _)

/-- The inverse on each such set is Lipschitz. The constant uses only the mass
seen by one positive real derivative of the same transform. -/
theorem stieltjes_stability (hμ : Integrable (fun a : ℝ≥0 => (1 + (a : ℝ))⁻¹) μ)
    (hd : 0 < d) (hz : d ≤ z.re) (hw : d ≤ w.re) (hR : ‖z‖ ≤ R) (hS : ‖w‖ ≤ R) :
    d^3 / R^2 * slopeMass μ R * ‖z-w‖ ≤
      (d+R) * ‖stieltjes μ z - stieltjes μ w‖ := by
  rw [stieltjes_difference hμ (hd.trans_le hz) (hd.trans_le hw), norm_mul,
    norm_sub_rev w z, mul_comm ‖z-w‖, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (divided_difference_bound hμ hd hz hw hR hS) (norm_nonneg _)

theorem stieltjes_injective (hμ : Integrable (fun a : ℝ≥0 => (1 + (a : ℝ))⁻¹) μ)
    (hne : μ ≠ 0) : InjOn (stieltjes μ) {v | 0 < v.re} := by
  intro z hz w hw he
  change 0 < z.re at hz
  change 0 < w.re at hw
  let R := max ‖z‖ ‖w‖
  have hd := lt_min hz hw
  have hR : 0 < R := hz.trans_le ((re_le_norm _).trans (le_max_left _ _))
  have hp := slopeMass_pos hμ hne hR
  have hl := stieltjes_stability hμ hd (min_le_left _ _) (min_le_right _ _)
    (le_max_left ‖z‖ ‖w‖) (le_max_right _ _)
  rw [he, sub_self, norm_zero, mul_zero] at hl
  by_contra hn
  have hr := norm_sub_pos_iff.mpr hn
  have ht : 0 < (min z.re w.re)^3 / R^2 * slopeMass μ R * ‖z-w‖ := by positivity
  exact ht.not_ge hl

/-- Stability when both the calibration and the measured response have errors. -/
theorem stieltjes_two_errors (hμ : Integrable (fun a : ℝ≥0 => (1 + (a : ℝ))⁻¹) μ)
    (hd : 0 < d) (hz : d ≤ z.re) (hw : d ≤ w.re) (hR : ‖z‖ ≤ R) (hS : ‖w‖ ≤ R)
    (reading : ℂ) {ε₁ ε₂ : ℝ} (h₁ : ‖stieltjes μ z - reading‖ ≤ ε₁)
    (h₂ : ‖reading - stieltjes μ w‖ ≤ ε₂) :
    d^3 / R^2 * slopeMass μ R * ‖z-w‖ ≤ (d+R) * (ε₁+ε₂) := by
  refine (stieltjes_stability hμ hd hz hw hR hS).trans ?_
  have h := dist_triangle (stieltjes μ z) reading (stieltjes μ w)
  simp only [dist_eq_norm] at h
  exact mul_le_mul_of_nonneg_left (h.trans (add_le_add h₁ h₂))
    (add_nonneg hd.le ((norm_nonneg _).trans hR))

end Quench
end
