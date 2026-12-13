import Kpz.Profile.ScatterCdfSecant

/-!
# Differentiating the first absolute moment

At points of differentiability the secants identify both one-sided
values of the cumulative distribution function. If that derivative
has a continuous derivative in turn, the original law has a
continuous density.
-/

noncomputable section
open Matrix Real MeasureTheory Filter Set
open scoped Topology ENNReal
namespace Kpz.Profile.Frequency

variable {μ : ProbabilityMeasure ℝ} {x y : ℝ} {g f : ℝ → ℝ}

theorem mass_derivative (hi : Integrable abs (μ : Measure ℝ))
    (hd : HasDerivAt (translatedMoment μ 1) y x) :
    (μ : Measure ℝ).real (Iic x) = (y+1)/2 ∧
    (μ : Measure ℝ).real (Iio x) = (y+1)/2 := by
  have hr : 2*(μ : Measure ℝ).real (Iic x)-1 ≤ y := by
    refine ge_of_tendsto hd.tendsto_slope_zero_right ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hp : 0 < h := hh
    rw [smul_eq_mul,← div_eq_inv_mul,le_div_iff₀ hp]
    linarith only [(abs_secant hi hp.le x).1]
  have hl : y ≤ 2*(μ : Measure ℝ).real (Iio x)-1 := by
    refine le_of_tendsto hd.tendsto_slope_zero_left ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hp : h < 0 := hh
    have hs := (abs_secant hi (neg_nonneg.mpr hp.le) (x+h)).2
    rw [add_neg_cancel_right] at hs
    rw [smul_eq_mul,←div_eq_inv_mul,div_le_iff_of_neg hp]
    linarith only [hs]
  have he := measureReal_mono (μ := (μ : Measure ℝ)) (Iio_subset_Iic_self (a := x))
  constructor <;> linarith

theorem null_singleton_of_derivative (hi : Integrable abs (μ : Measure ℝ))
    (hd : ∀ x, HasDerivAt (translatedMoment μ 1) (g x) x) :
    NullSingletonClass (μ : Measure ℝ) := by
  constructor
  intro x
  rw [←measureReal_eq_zero_iff,←Iic_sdiff_Iio_same,measureReal_sdiff Iio_subset_Iic_self
    measurableSet_Iio,(mass_derivative hi (hd x)).1,(mass_derivative hi (hd x)).2,sub_self]

theorem cdf_derivative (hi : Integrable abs (μ : Measure ℝ))
    (hd : ∀ x, HasDerivAt (translatedMoment μ 1) (g x) x)
    (hf : ∀ x, HasDerivAt g (2*f x) x) (x : ℝ) :
    HasDerivAt (fun y => (μ : Measure ℝ).real (Iic y)) (f x) x := by
  have he : (fun y => (μ : Measure ℝ).real (Iic y)) = fun y => (g y+1)/2 :=
    funext fun y => (mass_derivative hi (hd y)).1
  rw [he]
  exact (((hf x).add_const 1).div_const 2).congr_deriv (by ring)

theorem density_nonnegative
    (hf : ∀ x, HasDerivAt (fun y => (μ : Measure ℝ).real (Iic y)) (f x) x) (x : ℝ) :
    0 ≤ f x := by
  have hm : Monotone fun y => (μ : Measure ℝ).real (Iic y) :=
    fun _ _ h => measureReal_mono (Iic_subset_Iic.mpr h)
  rw [←(hf x).deriv]
  exact hm.deriv_nonneg

lemma cdf_interval (hc : Continuous f)
    (hf : ∀ x, HasDerivAt (fun y => (μ : Measure ℝ).real (Iic y)) (f x) x)
    (hxy : x ≤ y) : (μ : Measure ℝ).real (Ioc x y) = ∫ t in Ioc x y, f t := by
  rw [← Iic_sdiff_Iic,measureReal_sdiff (Iic_subset_Iic.mpr hxy) measurableSet_Iic,
    Iic_sdiff_Iic,←intervalIntegral.integral_of_le hxy,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hf z) (hc.intervalIntegrable x y)]

theorem measure_density (hc : Continuous f)
    (hf : ∀ x, HasDerivAt (fun y => (μ : Measure ℝ).real (Iic y)) (f x) x) :
    (μ : Measure ℝ) = volume.withDensity (fun x => ENNReal.ofReal (f x)) := by
  apply Measure.ext_of_Ioc
  intro x y hxy
  rw [withDensity_apply _ measurableSet_Ioc,
    ←ofReal_integral_eq_lintegral_ofReal (hc.intervalIntegrable x y).1
      (ae_of_all _ (density_nonnegative hf)),←cdf_interval hc hf hxy.le,ofReal_measureReal]

end Kpz.Profile.Frequency
