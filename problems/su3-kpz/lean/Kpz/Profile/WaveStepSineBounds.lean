module

public import Kpz.Profile.WaveStepSinc
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Bounds for the sine integral

Beyond the second zero of the sine, the tail estimate for
`sincSquare` suffices. On the first two half-periods monotonicity
reduces both bounds to the endpoint values.
-/

@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory FourierTransform SchwartzMap
open scoped Topology ENNReal ContDiff

namespace Kpz.Profile.Step

variable {u : ℝ}

lemma sineIntegral_deriv (u : ℝ) : HasDerivAt sineIntegral (sinc u) u :=
  intervalIntegral.integral_hasDerivAt_right (continuous_sinc.intervalIntegrable _ _)
    continuous_sinc.stronglyMeasurable.stronglyMeasurableAtFilter continuous_sinc.continuousAt

lemma sineIntegral_continuous : Continuous sineIntegral :=
  continuous_iff_continuousAt.mpr fun u => (sineIntegral_deriv u).continuousAt

lemma sineIntegral_nonneg (hu : 0 ≤ u) : 0 ≤ sineIntegral u := by
  rw [sineIntegral_formula hu]
  exact add_nonneg (intervalIntegral.integral_nonneg hu fun x _ => sincSquare_pos x)
    (div_nonneg (sub_nonneg.mpr (cos_le_one _)) hu)

lemma sineIntegral_linear (hu : 0 ≤ u) : sineIntegral u ≤ u := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := sinc) (a := 0) (b := u) (C := 1) fun x _ => by
      rw [Real.norm_eq_abs]; exact abs_sinc_le_one _
  rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg hu,one_mul] at h
  exact (le_abs_self _).trans h

lemma sineIntegral_tail (hu : 0 ≤ u) :
    sineIntegral u = π/2 - (∫ p in Ioi u, sincSquare p) + (1-cos u)/u := by
  rw [sineIntegral_formula hu,← sincSquare_mass,
    intervalIntegral.integral_Ioi_sub_Ioi sincSquare_integrable.integrableOn hu]

private lemma tail_upper (hu : 0 < u) :
    (∫ p in Ioi u, sincSquare p) ≤ 2 / u := by
  have he : (∫ p in Ioi u, 2 * p^(-2:ℝ)) = 2 / u := by
    rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) hu,
      show (-2:ℝ)+1 = -1 by norm_num,Real.rpow_neg_one]
    ring
  rw [← he]
  refine setIntegral_mono_on sincSquare_integrable.integrableOn
    ((integrableOn_Ioi_rpow_of_lt (by norm_num) hu).const_mul _) measurableSet_Ioi ?_
  intro p hp
  have h := hu.trans (mem_Ioi.mp hp)
  rw [sincSquare,Real.rpow_neg h.le,Real.rpow_two,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (by linarith [neg_one_le_cos p]) (sq_nonneg _)

private lemma tail_pi :
    1 / (4*π) ≤ ∫ p in Ioi π, sincSquare p := by
  have h : π ≤ 2*π := by linarith [pi_pos]
  have he : (∫ p in π..2*π, (1 - cos p) / (2*π)^2) = 1 / (4*π) := by
    rw [intervalIntegral.integral_div,intervalIntegral.integral_sub intervalIntegrable_const
      (continuous_cos.intervalIntegrable _ _),intervalIntegral.integral_const,smul_eq_mul,
      integral_cos,sin_pi,sin_two_pi]
    field_simp
    ring
  rw [← he]
  refine le_trans (b := ∫ p in π..2*π, sincSquare p)
    (intervalIntegral.integral_mono_on h ((continuous_const.sub continuous_cos).div_const _
      |>.intervalIntegrable _ _) sincSquare_integrable.intervalIntegrable ?_) ?_
  · intro p hp
    have hp' := pi_pos.trans_le hp.1
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr (cos_le_one _)) (by positivity)
      (pow_le_pow_left₀ hp'.le hp.2 _)
  rw [intervalIntegral.integral_of_le h]
  exact setIntegral_mono_set sincSquare_integrable.integrableOn
    (.of_forall sincSquare_pos) (.of_forall fun _ hx => hx.1)

private lemma half_period_decrease {a b : ℝ} (ha : π ≤ a) (hb : b ≤ 2*π) (h : a ≤ b) :
    sineIntegral b ≤ sineIntegral a := by
  rw [sineIntegral,sineIntegral,← intervalIntegral.integral_add_adjacent_intervals
    (continuous_sinc.intervalIntegrable 0 a) (continuous_sinc.intervalIntegrable a b)]
  have he : (∫ p in a..b, sinc p) ≤ ∫ _ in a..b, (0:ℝ) := by
    refine intervalIntegral.integral_mono_on h (continuous_sinc.intervalIntegrable _ _)
      intervalIntegrable_const ?_
    intro x hx
    have hx' := pi_pos.trans_le (ha.trans hx.1)
    have hs := sin_nonneg_of_nonneg_of_le_pi
      (sub_nonneg.mpr (ha.trans hx.1)) (by linarith [hx.2])
    rw [sinc_of_ne_zero hx'.ne']
    apply div_nonpos_of_nonpos_of_nonneg _ hx'.le
    simpa using (show sin ((x - π) + π) ≤ 0 by rw [sin_add_pi]; exact neg_nonpos.mpr hs)
  simpa using add_le_add_right he (∫ p in (0:ℝ)..a, sinc p)

private lemma large_argument (hu : 2*π ≤ u) :
    6/5 ≤ sineIntegral u ∧ sineIntegral u ≤ 32/15 := by
  have hp : 0 < u := by linarith [pi_pos]
  have h₁ : 2/u ≤ 1/3 := by rw [div_le_iff₀ hp]; linarith [pi_gt_d2]
  have h₂ : 0 ≤ (1-cos u)/u := div_nonneg (sub_nonneg.mpr (cos_le_one _)) hp.le
  have h₃ : (1-cos u)/u ≤ 2/u :=
    div_le_div_of_nonneg_right (by linarith [neg_one_le_cos u]) hp.le
  have h₄ : 0 ≤ ∫ p in Ioi u, sincSquare p := integral_nonneg sincSquare_pos
  rw [sineIntegral_tail hp.le]
  constructor <;> linarith [tail_upper hp,pi_gt_d2,pi_lt_d2]

lemma sineIntegral_lower (hu : π ≤ u) : 6/5 ≤ sineIntegral u := by
  rcases le_total (2*π) u with h|h
  · exact (large_argument h).1
  exact (large_argument le_rfl).1.trans (half_period_decrease hu le_rfl h)

private lemma sineIntegral_peak : sineIntegral π ≤ 32/15 := by
  rw [sineIntegral_tail pi_pos.le,cos_pi]
  have he : (1 - (-1:ℝ))/π - 1/(4*π) ≤ 32/15-3.15/2 := by
    field_simp
    linarith [pi_gt_d2]
  linarith [tail_pi,pi_lt_d2]

lemma sineIntegral_upper (hu : 0 ≤ u) : sineIntegral u ≤ 32/15 := by
  rcases le_total (2*π) u with h|h
  · exact (large_argument h).2
  rcases le_total π u with hm|hm
  · exact (half_period_decrease le_rfl h hm).trans sineIntegral_peak
  refine le_trans ?_ sineIntegral_peak
  unfold sineIntegral
  rw [← intervalIntegral.integral_add_adjacent_intervals (continuous_sinc.intervalIntegrable 0 u)
    (continuous_sinc.intervalIntegrable u π)]
  apply le_add_of_nonneg_right
  refine intervalIntegral.integral_nonneg hm fun x hx => ?_
  have hx' := hu.trans hx.1
  rcases hx'.eq_or_lt with h|h
  · simp [← h]
  rw [sinc_of_ne_zero h.ne']
  exact div_nonneg (sin_nonneg_of_nonneg_of_le_pi hx' hx.2) hx'

end Kpz.Profile.Step
