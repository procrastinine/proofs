module

public import Quench.Thermal.Removal

/-!
# The threshold for the power bound at a singular point

If b ≤ 2 and b < 1+x, a bound by dist(z,c)^x / |Re z|^b away
from the imaginary axis suffices for removability at c.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex Metric

namespace Quench.Thermal

def AxisBound (F : ℂ → ℂ) (c : ℂ) (x b : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ w in 𝓝[≠] c, w.re ≠ 0 →
    ‖F w‖ * |w.re| ^ b ≤ C * dist w c ^ x

variable {F : ℂ → ℂ} {c : ℂ} {x b : ℝ}

theorem AxisBound.small (h : AxisBound F c x b) (hc : c.re = 0)
    (hb : b ≤ 2) (hxb : b < 1+x) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ w in 𝓝[≠] c, ‖F w‖ * |w.re|^2 ≤ ε * dist w c := by
  obtain ⟨C,hC,h⟩ := h
  have hp := sub_pos.mpr hxb
  have ht : Tendsto (fun w => C * dist w c ^ (1+x-b)) (𝓝[≠] c) (𝓝 0) := by
    have hd := (continuous_id'.dist (continuous_const (y := c))).tendsto c
    have he := (hd.rpow_const (Or.inr hp.le)).const_mul C
    simpa [Real.zero_rpow hp.ne'] using he.mono_left (nhdsWithin_le_nhds (s := {c}ᶜ))
  filter_upwards [h,ht.eventually (gt_mem_nhds hε),self_mem_nhdsWithin] with w hw hε' hn
  have hd := dist_pos.mpr (show w ≠ c from hn)
  by_cases hz : w.re = 0
  · simpa only [hz,abs_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] using
      mul_nonneg hε.le hd.le
  have hr : |w.re| ≤ dist w c := by
    rw [dist_eq_norm]
    simpa only [sub_re,hc,sub_zero] using abs_re_le_norm (w-c)
  calc
    _ = ‖F w‖ * |w.re| ^ b * |w.re| ^ (2-b) := by
      rw [mul_assoc,← Real.rpow_add (abs_pos.mpr hz),add_sub_cancel,Real.rpow_two]
    _ ≤ C * dist w c ^ x * dist w c ^ (2-b) :=
      mul_le_mul (hw hz) (Real.rpow_le_rpow (abs_nonneg _) hr (sub_nonneg.mpr hb))
        (by positivity) (by positivity)
    _ = C * dist w c ^ (1+x-b) * dist w c := by
      rw [mul_assoc,← Real.rpow_add hd,mul_assoc,
        show x + (2-b) = (1+x-b) + 1 by ring,Real.rpow_add hd,Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right hε'.le hd.le

theorem AxisBound.removal (h : AxisBound F c x b) (hc : c.re = 0)
    (hb : b ≤ 2) (hxb : b < 1+x) (hd : ∀ᶠ z in 𝓝[≠] c, DifferentiableAt ℂ F z) :
    AnalyticAt ℂ (Function.update F c ((𝓝[≠] c).limUnder F)) c :=
  axis_removal hd (h.small hc hb hxb)

end Quench.Thermal
end
