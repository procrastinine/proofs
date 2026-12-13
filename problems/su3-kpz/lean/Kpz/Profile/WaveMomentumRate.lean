module

public import Kpz.Profile.WaveMomentumTent

/-!
# Uniform control of the first-moment profile from the quotient

A response error of size δ²k² is compensated by the singular momentum
density. Beyond order 1/δ we use the unit bounds instead. This gives
an error proportional to δ, independent of the displacement.
-/

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory
open scoped Topology ENNReal

namespace Kpz.Profile.UniformColour.Certificate.Clock

open Kpz.Transport

private lemma excess_difference {k δ r s : ℝ} (hd : 0 < δ)
    (hr : |r| ≤ 1) (hs : |s| ≤ 1) (he : |r-s| ≤ k^2*δ^2) (x : ℝ) :
    ‖2*(1-r)*cos (x*k) - 2*(1-s)*cos (x*k)‖ ≤
      Window.low (2/δ) δ k + Window.high (1/δ) k / 2 := by
  have ht : ‖2*(1-r)*cos (x*k) - 2*(1-s)*cos (x*k)‖ ≤ 2*|r-s| := by
    rw [Real.norm_eq_abs,← sub_mul,abs_mul,
      show 2*(1-r)-2*(1-s) = -(2*(r-s)) by ring,abs_neg,abs_mul,
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)
  refine ht.trans ?_
  unfold Window.low Window.high
  by_cases h : |k| < 2/δ
  · rw [ite_eq_left h]
    apply le_add_of_le_of_nonneg _ (by split <;> norm_num)
    exact (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  have h' : 1/δ < |k| :=
    (div_lt_div_of_pos_right (by norm_num : (1:ℝ) < 2) hd).trans_le (le_of_not_gt h)
  rw [ite_eq_right h, ite_eq_left h']
  linarith only [hr,hs,abs_sub r s]

private lemma excess_integral (G : ℝ → ℝ) (x : ℝ) :
    (∫ k, 2*(1-(1-k^2*G k))*cos (x*k) ∂momentumMeasure) =
      (∫ k, cos (x*k) * G k) / π := by
  have hm : Measurable (fun k => ENNReal.ofReal (weight 1 k / (2*π))) := by
    unfold weight
    fun_prop
  have hn (k : ℝ) : 0 ≤ weight 1 k / (2*π) := div_nonneg (weight_nonneg _ _) (by positivity)
  rw [momentumMeasure, integral_withDensity_eq_integral_toReal_smul hm (by simp), ← integral_div]
  apply integral_congr_ae
  filter_upwards [show ∀ᵐ k : ℝ, k ≠ 0 by simp [ae_iff]] with k hk
  rw [smul_eq_mul, ENNReal.toReal_ofReal (hn _), weight,
    show (-1-1:ℝ) = -2 by norm_num, Real.rpow_neg (abs_nonneg _), Real.rpow_two, sq_abs]
  field_simp
  ring

/-- Weighted L¹ comparison, with no regularity assumption beyond
measurability and no dependence on the offset x. -/
theorem excess_compare {R G : ℝ → ℝ} {δ : ℝ} (hd : 0 < δ)
    (hi : Integrable (fun k => 2*(1-R k)) momentumMeasure) (hm : Measurable G)
    (hr : ∀ k, |R k| ≤ 1) (hs : ∀ k, |1-k^2*G k| ≤ 1)
    (he : ∀ k, |R k - (1-k^2*G k)| ≤ k^2*δ^2) (x : ℝ) :
    |(∫ k, 2*(1-R k)*cos (x*k) ∂momentumMeasure) -
        (∫ k, cos (x*k)*G k) / π| ≤ 4*δ := by
  let F (k : ℝ) := 2*(1-R k)*cos (x*k)
  let H (k : ℝ) := 2*(1-(1-k^2*G k))*cos (x*k)
  have hiF : Integrable F momentumMeasure := hi.mul_bdd (by fun_prop) (c:=1)
    (.of_forall fun k => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)
  obtain ⟨hl₁,hl₂⟩ := Window.low_cost (show 0 < 2/δ by positivity) δ
  obtain ⟨hh₁,hh₂⟩ := Window.high_cost (show 0 < 1/δ by positivity)
  have hdom : Integrable (fun k => Window.low (2/δ) δ k + Window.high (1/δ) k / 2)
      momentumMeasure := hl₁.add (hh₁.div_const _)
  have hb : ∀ᵐ k ∂momentumMeasure, ‖F k - H k‖ ≤
      Window.low (2/δ) δ k + Window.high (1/δ) k / 2 :=
    .of_forall fun k => excess_difference hd (hr k) (hs k) (he k) x
  have hiD : Integrable (fun k => F k - H k) momentumMeasure :=
    hdom.mono' (hiF.aestronglyMeasurable.sub (show Measurable H by unfold H; fun_prop).aestronglyMeasurable) hb
  have hiH : Integrable H momentumMeasure := by
    exact (hiF.sub hiD).congr (.of_forall fun k => sub_sub_cancel (F k) (H k))
  rw [← excess_integral]
  change |(∫ k, F k ∂momentumMeasure) - ∫ k, H k ∂momentumMeasure| ≤ _
  rw [← integral_sub hiF hiH,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hdom hb).trans ?_
  rw [integral_add hl₁ (hh₁.div_const _), integral_div]
  refine (add_le_add hl₂ (div_le_div_of_nonneg_right hh₂ (by norm_num : (0:ℝ) ≤ 2))).trans_eq ?_
  field_simp
  ring

end Kpz.Profile.UniformColour.Certificate.Clock
