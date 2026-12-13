module

public import Quench.Response.Calibration
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The exactly calibrated power-law spectrum

In null energies a and b the density is a^(x-1) b^(x-1) / Γ(x)^2 on the open quadrant.
We verify the heat transform and the front for this measure. The uniqueness theorem then
identifies any spectrum measured on a discrete sequence of time scales with this one.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory Topology
open scoped NNReal ENNReal

namespace Quench

def powerDensity (x a : ℝ) : ℝ≥0∞ := ENNReal.ofReal (a ^ (x - 1) / Real.Gamma x)

def nullPower (x : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (powerDensity x)

instance nullPower_sFinite (x : ℝ) : SFinite (nullPower x) := by
  unfold nullPower
  infer_instance

/-- Measurable extension of the coordinate pair from the positive quadrant. -/
def toCone (p : ℝ × ℝ) : Cone := (p.1.toNNReal, p.2.toNNReal)

theorem toCone_measurable : Measurable toCone := by
  unfold toCone
  fun_prop

def powerSpectrum (x : ℝ) : Measure Cone :=
  ((nullPower x).prod (nullPower x)).map toCone

theorem powerDensity_measurable (x : ℝ) : Measurable (powerDensity x) := by
  unfold powerDensity
  fun_prop

theorem powerDensity_finite (x a : ℝ) : powerDensity x a < ∞ := ENNReal.ofReal_lt_top

theorem powerDensity_real {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    (powerDensity x a).toReal = a ^ (x - 1) / Real.Gamma x :=
  ENNReal.toReal_ofReal (div_nonneg (Real.rpow_nonneg ha.le _) (Real.Gamma_pos_of_pos hx).le)

theorem integral_nullPower {x s : ℝ} (hx : 0 < x) (hs : 0 < s) :
    ∫ a, Real.exp (-s * (a.toNNReal : ℝ)) ∂(nullPower x) = s ^ (-x) := by
  rw [nullPower, integral_withDensity_eq_integral_toReal_smul (powerDensity_measurable x)
    (ae_of_all _ (powerDensity_finite x))]
  calc
    _ = ∫ a : ℝ in Ioi 0, a ^ (x - 1) * Real.exp (-(s * a)) / Real.Gamma x := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro a ha
      simp only [powerDensity_real hx (show 0 < a from ha), Real.coe_toNNReal _ (le_of_lt ha),
        smul_eq_mul, neg_mul]
      ring
    _ = _ := by
      rw [integral_div, Real.integral_rpow_mul_exp_neg_mul_Ioi hx hs,
        mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos hx).ne', one_div,
        Real.inv_rpow hs.le, Real.rpow_neg hs.le]

theorem laplace_power {x s t : ℝ} (hx : 0 < x) (hs : 0 < s) (ht : 0 < t) :
    laplace (powerSpectrum x) s t = (s * t) ^ (-x) := by
  rw [laplace, powerSpectrum, integral_map toCone_measurable.aemeasurable
    (heat_measurable _ _).aestronglyMeasurable]
  exact (integral_prod_mul (μ := nullPower x) (ν := nullPower x)
    (fun a : ℝ => Real.exp (-s * (a.toNNReal : ℝ)))
    (fun a : ℝ => Real.exp (-t * (a.toNNReal : ℝ)))).trans (by
      rw [integral_nullPower hx hs, integral_nullPower hx ht, Real.mul_rpow hs.le ht.le])

theorem nullPower_integrable {x : ℝ} (hx : 0 < x) (hx' : x < 2) :
    Integrable (fun a : ℝ => ((1 + (a.toNNReal : ℝ))⁻¹) ^ 2) (nullPower x) := by
  rw [nullPower, integrable_withDensity_iff_integrable_smul' (powerDensity_measurable x)
    (ae_of_all _ (powerDensity_finite x))]
  let f (a : ℝ) := (powerDensity x a).toReal * ((1 + (a.toNNReal : ℝ))⁻¹) ^ 2
  have hm : Measurable f := by
    unfold f powerDensity
    fun_prop
  have hg := Real.Gamma_pos_of_pos hx
  have hf {a : ℝ} (ha : 0 < a) :
      ‖f a‖ = a ^ (x - 1) / Real.Gamma x * ((1 + a)⁻¹) ^ 2 := by
    simp only [f, powerDensity_real hx ha, Real.coe_toNNReal _ ha.le]
    exact Real.norm_of_nonneg (by positivity)
  change IntegrableOn f (Ioi 0) volume
  rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 by norm_num), integrableOn_union]
  constructor
  · have hi : IntegrableOn (fun a : ℝ => a ^ (x - 1)) (Ioc (0 : ℝ) 1) volume := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo, intervalIntegral.integrableOn_Ioo_rpow_iff one_pos]
      linarith
    refine (hi.div_const (Real.Gamma x)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    rw [hf ha.1]
    have h0 : 0 < a := ha.1
    apply mul_le_of_le_one_right (by positivity)
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  · have hi := integrableOn_Ioi_rpow_of_lt (by linarith : x - 1 - 2 < -1) one_pos
    refine (hi.div_const (Real.Gamma x)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    have hp : 0 < a := one_pos.trans ha
    rw [hf hp, Real.rpow_sub hp (x-1) 2, Real.rpow_two]
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ (1+a)⁻¹)
      (inv_anti₀ hp (by linarith : a ≤ 1+a)) 2
    refine (mul_le_mul_of_nonneg_left h
      (by positivity : 0 ≤ a ^ (x-1) / Real.Gamma x)).trans_eq ?_
    rw [inv_pow]
    ring

theorem powerSpectrum_integrable {x : ℝ} (hx : 0 < x) (hx' : x < 2) :
    Integrable weight (powerSpectrum x) := by
  rw [powerSpectrum, integrable_map_measure weight_measurable.aestronglyMeasurable
    toCone_measurable.aemeasurable]
  have h := nullPower_integrable hx hx'
  simpa only [Function.comp_def, weight, toCone, mul_pow] using h.mul_prod h

/-- The power-law example satisfies the front tests without a separate causality input. -/
theorem powerSpectrum_front {x : ℝ} (hx : 0 < x) (hx' : x < 2) :
    Front (powerSpectrum x) := by
  apply (front_iff_radial (powerSpectrum_integrable hx hx')).mpr
  intro s t hs ht
  have hst := mul_pos hs ht
  have hp := Real.sqrt_pos.mpr hst
  rw [laplace_power hx hs ht, laplace_power hx hp hp, Real.mul_self_sqrt hst.le]

theorem autocorrelation_power {x c t : ℝ} (hx : 0 < x) (hc : 0 < c) (ht : 0 < t) :
    autocorrelation (powerSpectrum x) c t = t ^ (-2*x) := by
  rw [autocorrelation, laplace_power hx (mul_pos ht hc) (div_pos ht hc),
    show t * c * (t / c) = t ^ (2 : ℝ) by rw [Real.rpow_two]; field_simp,
    ← Real.rpow_mul ht.le]
  congr 1
  ring

/-- **Power-law universality.** No regularity of the unknown spectrum is imposed.
The conclusion determines every spectral set and excludes extra boundary weights. -/
theorem power_law_spectrum {μ : Measure Cone} (hμ : Integrable weight μ) (hf : Front μ)
    {x c a d A : ℝ} (hx : 0 < x) (hx' : x < 2) (hc : 0 < c) (ha : 0 < a)
    (hd : 0 < d) (hA : 0 ≤ A)
    (hm : ∀ k : ℕ, autocorrelation μ c (a + k * d) = A * (a + k * d) ^ (-2*x)) :
    μ = ENNReal.ofReal A • powerSpectrum x := by
  apply calibrated_spectrum hμ (powerSpectrum_integrable hx hx') hf (powerSpectrum_front hx hx')
    hc one_pos ha hd hA
  intro k
  rw [autocorrelation_power hx one_pos (by positivity)]
  exact hm k

end Quench
end
