module

public import Kpz.Profile.WaveMomentumBase
public import Kpz.Profile.WaveUniformFixed
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Cost of removing small and large momenta

The chord of a spatial increment is at most the length of the
corresponding arc, and also at most two. These two bounds cancel the
singularity at the origin and give an integrable tail at infinity.
-/

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory
open scoped Topology ENNReal

namespace Kpz.Profile.UniformColour.Certificate.Clock.Window

open Kpz.Transport

variable {l H : ℝ}

def low (l x k : ℝ) := if |k| < l then 2*(x*k)^2 else 0

def high (H k : ℝ) : ℝ := if H < |k| then 8 else 0

lemma low_measurable (l x : ℝ) : Measurable (low l x) := by
  exact Measurable.ite (measurableSet_lt continuous_abs.measurable measurable_const) (by fun_prop)
    measurable_const

lemma high_measurable (H : ℝ) : Measurable (high H) := by
  exact Measurable.ite (measurableSet_lt measurable_const continuous_abs.measurable) measurable_const
    measurable_const

private lemma density_measurable : Measurable (fun k => ENNReal.ofReal (weight 1 k / (2*π))) := by
  unfold weight
  fun_prop

private lemma weight_sq (k : ℝ) : weight 1 k = (k^2)⁻¹ := by
  rw [weight,show (-1-1:ℝ) = -2 by norm_num,Real.rpow_neg (abs_nonneg _),Real.rpow_two,
    sq_abs]

lemma low_cost (hl : 0 < l) (x : ℝ) :
    Integrable (low l x) momentumMeasure ∧
    (∫ k, low l x k ∂momentumMeasure) ≤ l*x^2 := by
  have he : (fun k => (weight 1 k / (2*π)) * low l x k) =ᵐ[volume]
      (Ioo (-l) l).indicator (fun _ => x^2/π) := by
    filter_upwards [show ∀ᵐ k : ℝ, k ≠ 0 by simp [ae_iff]] with k hk
    simp only [low,Set.indicator,mem_Ioo,← abs_lt,weight_sq]
    split
    · field_simp
    · ring
  have hn (k : ℝ) : 0 ≤ weight 1 k / (2*π) :=
    div_nonneg (weight_nonneg _ _) (by positivity)
  rw [momentumMeasure,integrable_withDensity_iff_integrable_smul' density_measurable (by simp),
    integral_withDensity_eq_integral_toReal_smul density_measurable (by simp)]
  simp only [smul_eq_mul,ENNReal.toReal_ofReal (hn _)]
  constructor
  · rw [integrable_congr he,integrable_indicator_iff measurableSet_Ioo]
    exact integrableOn_const measure_Ioo_lt_top.ne
  rw [integral_congr_ae he,integral_indicator measurableSet_Ioo,setIntegral_const,
    Real.volume_real_Ioo,smul_eq_mul,max_eq_left (by linarith only [hl])]
  rw [← mul_div_assoc,div_le_iff₀ Real.pi_pos]
  nlinarith only [mul_le_mul_of_nonneg_left (show 2 ≤ π by linarith [Real.pi_gt_three])
    (show 0 ≤ l*x^2 by positivity)]

lemma high_cost (hH : 0 < H) :
    Integrable (high H) momentumMeasure ∧
    (∫ k, high H k ∂momentumMeasure) ≤ 4/H := by
  have he : (∫ k, high H k ∂momentumMeasure) = 8/(π*H) := by
    let f := (Ioi H).indicator (fun k : ℝ => k^(-2:ℝ))
    have hx (k : ℝ) : weight 1 k / (2*π) * high H k = 4/π * f |k| := by
      simp only [weight,show (-1-1:ℝ) = -2 by norm_num,high,f,Set.indicator,mem_Ioi]
      split <;> ring
    have hn (k : ℝ) : 0 ≤ weight 1 k / (2*π) :=
      div_nonneg (weight_nonneg _ _) (by positivity)
    rw [momentumMeasure,integral_withDensity_eq_integral_toReal_smul density_measurable (by simp)]
    simp only [smul_eq_mul,ENNReal.toReal_ofReal (hn _),hx]
    rw [integral_const_mul,integral_comp_abs (f := f)]
    unfold f
    rw [setIntegral_indicator measurableSet_Ioi,Ioi_inter_Ioi,max_eq_right hH.le,
      integral_Ioi_rpow_of_lt (by norm_num) hH,show (-2+1:ℝ) = -1 by norm_num,Real.rpow_neg_one]
    ring
  rw [he]
  refine ⟨Integrable.of_integral_ne_zero (he.trans_ne (by positivity)),?_⟩
  rw [div_le_div_iff₀ (by positivity) hH]
  nlinarith only [mul_le_mul_of_nonneg_right
    (show 2 ≤ π by linarith [Real.pi_gt_three]) hH.le]

lemma chord_cost (x p : ℝ) :
    ‖1-phase (x*p)‖^2 = 2-2*cos (x*p) ∧
    ‖1-phase (x*p)‖^2 ≤ (x*p)^2 ∧ ‖1-phase (x*p)‖^2 ≤ 4 := by
  rw [← show phase 0 = 1 by simp [phase],chord,zero_sub,cos_neg]
  exact ⟨rfl,by linarith only [Real.one_sub_sq_div_two_le_cos (x:=x*p)],
    by linarith only [Real.neg_one_le_cos (x*p)]⟩

lemma bound {p r w ε : ℝ} (hr : |r| ≤ 1) (hw : |w| ≤ 1)
    (he : 0 ≤ ε) (hc : |p| ∈ Icc l H → |r-w| ≤ ε) (x : ℝ) :
    ‖1-phase (x*p)‖^2 * |r-w| ≤ ε * ‖1-phase (x*p)‖^2 + low l x (-p) + high H (-p) := by
  have h := (abs_sub r w).trans (add_le_add hr hw)
  have ht := mul_le_mul_of_nonneg_left h (sq_nonneg ‖1-phase (x*p)‖)
  have hs := mul_nonneg he (sq_nonneg ‖1-phase (x*p)‖)
  obtain ⟨_,hh,hu⟩ := chord_cost x p
  simp only [low,high,abs_neg,mul_neg,neg_sq]
  split_ifs with hl hH hH
  · linarith only [ht,hs,hh]
  · linarith only [ht,hs,hh]
  · linarith only [ht,hs,hu]
  linarith only [mul_le_mul_of_nonneg_left (hc ⟨le_of_not_gt hl,le_of_not_gt hH⟩)
    (sq_nonneg ‖1-phase (x*p)‖)]

end Kpz.Profile.UniformColour.Certificate.Clock.Window
