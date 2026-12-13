import Kpz.Profile.WaveMomentumPacket
import Kpz.Defs

/-!
# Exact momentum coordinates for the spectral cut

Changing variables by the tangent of half the lattice momentum cancels
the lattice dispersion exactly. The resulting singular measure is the
same at every positive scale, so that a common probability packet can
be used when passing to limits.
-/

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Kpz.Headline.Static
open Kpz.Profile.UniformColour.Certificate.Clock Kpz.Transport

/-- Momentum on the lattice corresponding to a continuum momentum p. -/
def chart (N p : ℝ) := 2*arctan (p/(2*N^2))

def density (N k : ℝ) := ENNReal.ofReal (1/Dk k^2/N^2)

lemma chart_measurable (N : ℝ) : Measurable (chart N) := by unfold chart; fun_prop

lemma density_measurable (N : ℝ) : Measurable (density N) := by unfold density Dk; fun_prop

variable {N : ℝ}

lemma chart_inj (hn : 0 < N) : Function.Injective (chart N) := by
  intro p q h
  unfold chart at h
  have he := congrArg Real.tan ((mul_right_injective₀ (by norm_num : (2:ℝ) ≠ 0)) h)
  rw [Real.tan_arctan,Real.tan_arctan] at he
  exact (div_left_inj₀ (by positivity : 2*N^2 ≠ 0)).mp he

lemma chart_image (hn : 0 < N) : (chart N) '' univ = Ioo (-π) π := by
  ext x
  constructor
  · rintro ⟨p,_,rfl⟩
    unfold chart
    constructor
    · linarith only [Real.neg_pi_div_two_lt_arctan (p/(2*N^2))]
    linarith only [Real.arctan_lt_pi_div_two (p/(2*N^2))]
  rintro ⟨hl,hr⟩
  refine ⟨tan (x/2)*(2*N^2),mem_univ _,?_⟩
  rw [chart,mul_div_cancel_right₀ _ (by positivity),arctan_tan (by linarith) (by linarith)]
  ring

private def slope (N p : ℝ) := 1/(N^2*(1+(p/(2*N^2))^2))

private lemma chart_deriv (hn : 0 < N) (p : ℝ) :
    HasDerivAt (chart N) (slope N p) p := by
  refine (((hasDerivAt_id' p).div_const (2*N^2)).arctan.const_mul 2).congr_deriv ?_
  unfold slope
  field_simp

lemma dispersion (N p : ℝ) :
    Dk (chart N p)^2 = (p/N^2)^2/(1+(p/(2*N^2))^2) := by
  rw [Dk,chart,mul_div_cancel_left₀ _ (by norm_num),sin_arctan,mul_pow,sq_abs,div_pow,
    sq_sqrt (by positivity)]
  ring

lemma dispersion_bound (hn : 0 < N) (p : ℝ) :
    Dk (chart N p)^2*N^4 ≤ p^2 := by
  rw [dispersion]
  calc
    _ ≤ (p/N^2)^2*N^4 := by
      gcongr
      exact div_le_self (sq_nonneg _) (by linarith only [sq_nonneg (p/(2*N^2))])
    _ = _ := by field_simp

private lemma density_chart (hn : 0 < N) (p : ℝ) :
    ENNReal.ofReal (weight 1 p/(2*π)) = ENNReal.ofReal (2*π)⁻¹ *
      (ENNReal.ofReal |slope N p| * density N (chart N p)) := by
  rw [density,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [weight,show (-1-1:ℝ) = -2 by norm_num,Real.rpow_neg (abs_nonneg p),Real.rpow_two,
    sq_abs,dispersion,slope,abs_of_pos (by positivity)]
  by_cases hp : p = 0
  · simp [hp]
  field_simp

lemma chart_measure (hn : 0 < N) :
    momentumMeasure.map (chart N) =
      (ENNReal.ofReal (2*π)⁻¹ • volume.restrict (Ioc (-π) π)).withDensity (density N) := by
  ext s hs
  rw [Measure.map_apply (chart_measurable N) hs,momentumMeasure,
    withDensity_apply _ ((chart_measurable N) hs),withDensity_apply _ hs,
    ← lintegral_indicator ((chart_measurable N) hs),← lintegral_indicator hs,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc, lintegral_smul_measure,← chart_image hn,
    lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
      (fun x _ => (chart_deriv hn x).hasDerivWithinAt) (chart_inj hn).injOn,
    setLIntegral_univ,smul_eq_mul,← lintegral_const_mul' _ _ (by simp)]
  apply lintegral_congr
  intro p
  by_cases hp : chart N p ∈ s
  · rw [indicator_of_mem (show p ∈ chart N ⁻¹' s from hp),indicator_of_mem hp]
    exact density_chart hn p
  rw [indicator_of_notMem (show p ∉ chart N ⁻¹' s from hp),indicator_of_notMem hp]
  simp

end Kpz.Headline.Static
