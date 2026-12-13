module

public import Kpz.Profile.WaveStepWeights

/-!
# Scale bounds for the two branch integrals

For small z the portion up to 1/z costs O(z) by the linear bound
for the sine integral. The rest has weight of order z and, beyond
2/z, gives a strictly positive contribution of this order.
-/

@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory FourierTransform SchwartzMap
open scoped Topology ENNReal ContDiff

namespace Kpz.Profile.Step
namespace Sine

variable {z a r b t T : ℝ}

lemma total_nonneg (hb : 0 ≤ b) (hr : 0 ≤ r+a) : 0 ≤ total b a r := by
  apply setIntegral_nonneg measurableSet_Ioi
  intro t ht
  exact weighted_nonneg hb (by linarith [mem_Ioi.mp ht])

lemma pointwise (hb : 0 ≤ b) (ha : a ≤ 1) (ht : 0 ≤ t)
    (ht' : 0 ≤ t+a) (h : t ≤ T) : weighted b a t ≤ 2*b*(T+1) := by
  have he : 0 ≤ arg b a t := by unfold arg; positivity
  refine (mul_le_mul_of_nonneg_left (sineIntegral_linear he) (weight_nonneg _ _)).trans ?_
  rw [weight,arg,show 2/(3*t+2*a)^2*(b*t^2*(t+a)) =
    2*b*(t+a)*(t^2/(3*t+2*a)^2) by ring]
  have h₁ : t ≤ 3*t+2*a := by linarith
  exact (mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀
    (pow_le_pow_left₀ ht h₁ _) (sq_nonneg _))).trans
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

lemma total_small (hz : 0 < z) (hz' : z ≤ 1)
    (ha : 0 < 3*r+2*a) (ha' : a ≤ 1) (hr : 0 ≤ r+a) (h₀ : 0 ≤ r)
    (h₁ : r ≤ 1) : total (z^3) a r ≤ 6*z := by
  let T := 1/z
  have hp : 0 < T := by unfold T; positivity
  have ht : 1 ≤ T := (le_div_iff₀ hz).mpr (by simpa using hz')
  have hT := h₁.trans ht
  have hb : 0 ≤ z^3 := by positivity
  have hi := weighted_integrable hb ha hr
  have hi' := hi.mono_set (Ioi_subset_Ioi hT)
  have he : (∫ t in r..T, weighted (z^3) a t) ≤ 4*z := by
    have hw := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      (hi.mono_set Ioc_subset_Ioi_self)
    refine (intervalIntegral.integral_mono_on hT hw
      (g := fun _ => 2*z^3*(T+1)) intervalIntegrable_const
      (fun _ hx => pointwise hb ha' (h₀.trans hx.1) (by linarith [hx.1]) hx.2)).trans ?_
    rw [intervalIntegral.integral_const,smul_eq_mul]
    refine le_trans (b := T * (2*z^3*(T+T))) ?_ ?_
    · gcongr
      linarith
    unfold T
    field_simp
    linarith
  have he' : total (z^3) a T ≤ 2*z := by
    have hd : T ≤ 3*T+2*a := by linarith
    refine (total_upper hb (hp.trans_le hd) (by linarith)).trans ?_
    have hm : mass a T ≤ 2/(3*T) := div_le_div_of_nonneg_left
      (by norm_num) (by positivity) (by gcongr)
    refine (mul_le_mul_of_nonneg_right hm (by norm_num : (0:ℝ) ≤ 32/15)).trans ?_
    unfold T
    field_simp
    linarith
  rw [total,← intervalIntegral.integral_interval_add_Ioi hi hi']
  unfold total at he'
  linarith

lemma total_scale_lower (hz : 0 < z) :
    (2/15) * min z 1 ≤ total (z^3) (-1) 1 := by
  let m := min z 1
  let T := 2/m
  have hm : 0 < m := by unfold m; positivity
  have hm' : m ≤ 1 := min_le_right _ _
  have hp : 0 < T := by unfold T; positivity
  have hT : 2 ≤ T := (le_div_iff₀ hm).mpr (by linarith)
  have he : 2 ≤ z*T := by
    rw [show z*T = z*2/m by unfold T; ring,le_div_iff₀ hm]
    linarith [show m ≤ z from min_le_left _ _]
  have hw : π ≤ arg (z^3) (-1) T := by
    have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) he 3
    have h₂ := mul_le_mul_of_nonneg_left
      (show T/2 ≤ T + -1 by linarith) (show 0 ≤ z^3*T^2 by positivity)
    rw [mul_pow] at h₁
    unfold arg
    linarith [pi_lt_d2]
  refine le_trans ?_ (total_lower (by positivity) (by norm_num : (0:ℝ)<3*1+2*(-1))
    (by norm_num) (by linarith) hp.le hw)
  have hm₁ : 2/(3*(3*T)) ≤ mass (-1) T := div_le_div_of_nonneg_left
    (by norm_num) (by linarith) (by linarith)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm₁ (by norm_num : (0:ℝ) ≤ 6/5))
  change 2/15*m ≤ _
  unfold T
  field_simp
  linarith

lemma total_large_lower (hb : 0 ≤ b) (h : π ≤ 4*b/27) :
    (2/9+16/33)*(6/5) ≤ total b 1 0 + total b (-1) 1 := by
  have h₁ := total_lower hb (by norm_num : (0:ℝ)<3*0+2*1)
    (by norm_num) (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num) (by unfold arg; linarith)
  have h₂ := total_lower hb (by norm_num : (0:ℝ)<3*1+2*(-1))
    (by norm_num) (by norm_num : (1:ℝ) ≤ 9/8) (by norm_num) (by unfold arg; linarith)
  unfold mass at h₁ h₂
  linarith

end Sine
end Kpz.Profile.Step
