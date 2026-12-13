import Kpz.Profile.ScatterOpticalTilt
import Kpz.Profile.ScatterOpticalTent

/-!
# Uniform bounds for translated triangular tests

Reflection symmetry makes each characteristic function real, hence
the same error estimate controls all translations of the test. We
also record a bound for the mass on compact intervals that applies
to the infinite limiting measure.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology ENNReal ComplexConjugate

namespace Kpz.Profile.Optical
open Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum

variable {μ ν : Measure ℝ} {a r h B D : ℝ}

lemma measure_bound {R : ℝ} (hr : 0 < R) (hi : Integrable (kernT R⁻¹) μ)
    (hb : (∫ x, kernT R⁻¹ x ∂μ) ≤ B) :
    μ (Icc (-R) R) < ∞ ∧ μ.real (Icc (-R) R) ≤ 2*R^2*B := by
  have hc : ∀ x ∈ Icc (-R) R, (1:ℝ) ≤ 2*R^2*kernT R⁻¹ x := by
    intro x hx
    have hx' : |x*R⁻¹| ≤ 1 := by
      rw [abs_mul,abs_of_pos (inv_pos.mpr hr),← div_eq_mul_inv,div_le_one hr]
      exact abs_le.mpr hx
    have hk := mul_le_mul_of_nonneg_left (kernT_ge hx') (by positivity : 0 ≤ 2*R^2)
    refine le_trans ?_ hk
    rw [inv_pow]
    field_simp
    norm_num
  have ht : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Icc (-R) R) μ := by
    apply (hi.const_mul (2*R^2)).integrableOn.mono' (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [norm_one]
    exact hc x hx
  refine ⟨by simpa using ht, ?_⟩
  have hu := setIntegral_mono_on ht (hi.const_mul (2*R^2)).integrableOn measurableSet_Icc hc
  rw [setIntegral_const,smul_eq_mul,mul_one,integral_const_mul] at hu
  refine hu.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (setIntegral_le_integral hi (ae_of_all _ (kernT_nonneg _))).trans hb

private lemma real_symm (hμ : μ.map (fun x => -x) = μ) (t : ℝ) :
    (charFun μ t).im = 0 := by
  have hh := congrArg Complex.im (symmetric_charFun hμ t)
  rw [charFun_neg,Complex.conj_im] at hh
  linarith

private lemma shifted_error (hμ : μ.map (fun x => -x) = μ)
    (hν : ν.map (fun x => -x) = ν) (z t : ℝ) :
    |(charFun (μ.map (fun x => x-z)) t).re - (charFun (ν.map (fun x => x-z)) t).re| ≤
    |(charFun μ t).re - (charFun ν t).re| := by
  simp only [sub_eq_add_neg,charFun_map_add_const,Complex.mul_re,
    real_symm hμ,real_symm hν,zero_mul,neg_zero,add_zero]
  rw [←neg_mul,←add_mul,abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) ((Complex.abs_re_le_norm _).trans ?_)
  rw [Complex.norm_exp]
  simp

lemma shifted_tent_bound [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ.map (fun x => -x) = μ) (hν : ν.map (fun x => -x) = ν)
    (hr : 0 ≤ r) (hr' : r ≤ 2) (ha : 0 < a) (ha1 : a ≤ 1) (hB : 0 ≤ B)
    (hb : ∀ t, |(charFun μ t).re - (charFun ν t).re| ≤ B)
    (he : ∀ t, |(charFun μ t).re - (charFun ν t).re| ≤ B*a^4*(1+t^2)) (z : ℝ) :
    |(∫ x, tent r (x-z) ∂μ) - ∫ x, tent r (x-z) ∂ν| ≤ tentConstant * B*a := by
  have hz : Measurable (fun x : ℝ => x-z) := by fun_prop
  have hl := tent_bound (μ := μ.map (fun x => x-z)) (ν := ν.map (fun x => x-z))
    hr hr' ha ha1 hB (fun t => (shifted_error hμ hν z t).trans (hb t))
    (fun t => (shifted_error hμ hν z t).trans (he t))
  rwa [integral_map hz.aemeasurable (tent_measurable r).aestronglyMeasurable,
    integral_map hz.aemeasurable (tent_measurable r).aestronglyMeasurable] at hl

lemma shifted_tilt_bound (hμ : μ.map (fun x => -x) = μ) (hν : ν.map (fun x => -x) = ν)
    (hi : ∀ t, Integrable (kernT t) μ) (hj : ∀ t, Integrable (kernT t) ν)
    (hh : |h| ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 2) (ha : 0 < a) (ha1 : a ≤ 1)
    (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hbμ : (∫ x, kernT h x ∂μ) ≤ B) (hbν : (∫ x, kernT h x ∂ν) ≤ B)
    (he : ∀ t, |(∫ x, kernT t x ∂μ) - ∫ x, kernT t x ∂ν| ≤ D*a^4*(1+t^2)) (z : ℝ) :
    |(∫ x, tent r (x-z) ∂tilt μ h) - ∫ x, tent r (x-z) ∂tilt ν h| ≤
      tentConstant*(2*B+3*D)*a := by
  have := tilt_finite (hi h)
  have := tilt_finite (hj h)
  apply shifted_tent_bound (tilt_symmetric hμ h) (tilt_symmetric hν h)
    hr hr' ha ha1 (by positivity) _ _ z
  · intro t
    rw [← tilt_mass] at hbμ hbν
    exact (abs_sub _ _).trans ((add_le_add
      ((Complex.abs_re_le_norm _).trans (norm_charFun_le t))
      ((Complex.abs_re_le_norm _).trans (norm_charFun_le t))).trans (by linarith))
  intro t
  refine (tilt_difference hi hj (by positivity) he hh t).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith [mul_nonneg hB (pow_nonneg ha.le 4)]

end Kpz.Profile.Optical
