import Kpz.Profile.ScatterOpticalMeasure

/-!
# Recovering a finite cosine transform from spatial moments

Multiplication by the second-moment kernel makes the limiting current
measure finite. Its cosine transform is an exact centered difference
of spatial moments, including the contribution at frequency zero.
-/

noncomputable section
open Matrix Filter Set MeasureTheory
open scoped Topology ENNReal ComplexConjugate

namespace Kpz.Profile.Optical
open Kpz.Setting Kpz.Rows Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum

variable {μ ν : Measure ℝ} {h r : ℝ}

def tilt (μ : Measure ℝ) (h : ℝ) : Measure ℝ :=
  μ.withDensity (fun x => ENNReal.ofReal (kernT h x))

lemma tilt_finite (hi : Integrable (kernT h) μ) : IsFiniteMeasure (tilt μ h) :=
  isFiniteMeasure_withDensity ((lintegral_ofReal_ne_top_iff_integrable
    hi.aestronglyMeasurable (ae_of_all _ (kernT_nonneg h))).mpr hi)

lemma tilt_set (μ : Measure ℝ) (h : ℝ) {S : Set ℝ} (hs : MeasurableSet S) :
    (tilt μ h).real S = ∫ x in S, kernT h x ∂μ := by
  rw [Measure.real,tilt,withDensity_apply _ hs,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (kernT_nonneg h))
      (measurable_kernT h).aestronglyMeasurable]

lemma tilt_mass (μ : Measure ℝ) (h : ℝ) :
    (tilt μ h).real univ = ∫ x, kernT h x ∂μ := by
  rw [tilt_set μ h MeasurableSet.univ, setIntegral_univ]

lemma tilt_integral (μ : Measure ℝ) (h : ℝ) (f : ℝ → ℝ) :
    (∫ x, f x ∂tilt μ h) = ∫ x, kernT h x * f x ∂μ := by
  rw [tilt,integral_withDensity_eq_integral_toReal_smul
      (measurable_kernT h).ennreal_ofReal (by simp)]
  simp only [ENNReal.toReal_ofReal (kernT_nonneg _ _),smul_eq_mul]

lemma tilt_symmetric (hμ : μ.map (fun x => -x) = μ) (h : ℝ) :
    (tilt μ h).map (fun x => -x) = tilt μ h := by
  apply symmetric_density hμ (measurable_kernT h).ennreal_ofReal
  intro x
  simp [kernT,neg_mul]

private lemma centered_kernel (h t x : ℝ) :
    kernT h x * Real.cos (x*t) =
      (kernT (t+h) x + kernT (t-h) x - 2*kernT t x)/2 := by
  by_cases hx : x = 0
  · simp only [hx,kernT,↓reduceIte,zero_mul,Real.cos_zero]
    ring
  simp only [kernT,ite_eq_right hx,mul_add,mul_sub,Real.cos_add,Real.cos_sub]
  ring

lemma tilt_cosine (hi : ∀ t, Integrable (kernT t) μ) (h t : ℝ) :
    (charFun (tilt μ h) t).re =
      ((∫ x, kernT (t+h) x ∂μ) + (∫ x, kernT (t-h) x ∂μ) -
        2*(∫ x, kernT t x ∂μ))/2 := by
  have := tilt_finite (hi h)
  rw [← integral_cos_eq_re_charFun, tilt_integral]
  simp_rw [centered_kernel h t]
  have hsum : Integrable (fun x => kernT (t+h) x + kernT (t-h) x) μ :=
    (hi (t+h)).add (hi (t-h))
  rw [integral_div,integral_sub hsum ((hi _).const_mul _),
    integral_add (hi _) (hi _),integral_const_mul]

lemma tilt_difference (hμ : ∀ t, Integrable (kernT t) μ)
    (hν : ∀ t, Integrable (kernT t) ν)
    {D : ℝ} (hD : 0 ≤ D)
    (he : ∀ t, |(∫ x, kernT t x ∂μ) - ∫ x, kernT t x ∂ν| ≤ D * (1+t^2))
    (hh : |h| ≤ 1) (t : ℝ) :
    |(charFun (tilt μ h) t).re - (charFun (tilt ν h) t).re| ≤ 3 * D * (1+t^2) := by
  rw [tilt_cosine hμ,tilt_cosine hν,abs_le]
  have hx : D*h^2 ≤ D := by
    have ha : |h|^2 ≤ 1 := pow_le_one₀ (abs_nonneg h) hh
    rw [sq_abs] at ha
    exact mul_le_of_le_one_right hD ha
  obtain ⟨hp,hp'⟩ := abs_le.mp (he (t+h))
  obtain ⟨hm,hm'⟩ := abs_le.mp (he (t-h))
  obtain ⟨ht,ht'⟩ := abs_le.mp (he t)
  constructor <;> linarith [mul_nonneg hD (sq_nonneg t)]

private lemma kernel_lower {x : ℝ} (hh : 0 ≤ h) (hh' : h ≤ 1/2) (hx : |x| ≤ 2) :
    (1-h)*h^2 ≤ kernT h x := by
  by_cases hx0 : x = 0
  · rw [hx0,kernT,ite_eq_left rfl]; nlinarith [pow_nonneg hh 3]
  have hxt : |x*h| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg hh]
    nlinarith
  have hc := (le_abs_self _).trans (Real.cos_bound hxt)
  have hx2 : x^2 ≤ 4 := by nlinarith [sq_abs x,abs_nonneg x]
  have h4 : |x*h|^4 = (x*h)^4 := by rw [show 4=2*2 by rfl,pow_mul,sq_abs,pow_mul]
  rw [h4] at hc
  rw [kernT,ite_eq_right hx0,le_div_iff₀ (sq_pos_of_ne_zero hx0)]
  have hsmall : 5/48 * (x^2*h) ≤ 1 := by nlinarith
  linear_combination 2*hc + (x^2*h^3)*hsmall

lemma tilt_interval_lower (hi : Integrable (kernT h) μ)
    (hh : 0 ≤ h) (hh' : h ≤ 1/2) (hr : r ≤ 2)
    (hf : μ (Icc (-r) r) < ∞) :
    (1-h)*h^2*μ.real (Icc (-r) r) ≤ (tilt μ h).real (Icc (-r) r) := by
  rw [tilt_set μ h measurableSet_Icc,mul_comm,←smul_eq_mul,←setIntegral_const]
  exact setIntegral_mono_on (integrableOn_const hf.ne) hi.integrableOn measurableSet_Icc
    fun x hx => kernel_lower hh hh' ((abs_le.mpr hx).trans hr)

lemma tilt_interval_upper (hi : Integrable (kernT h) μ)
    (hf : μ (Icc (-r) r) < ∞) :
    (tilt μ h).real (Icc (-r) r) ≤ h^2*μ.real (Icc (-r) r) := by
  rw [tilt_set μ h measurableSet_Icc,mul_comm,←smul_eq_mul,←setIntegral_const]
  exact setIntegral_mono_on hi.integrableOn (integrableOn_const hf.ne) measurableSet_Icc
    fun x _ => kernT_le _ _

end Kpz.Profile.Optical
