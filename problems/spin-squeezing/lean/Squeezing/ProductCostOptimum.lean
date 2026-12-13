module

public import Squeezing.ProductCostFamily

@[expose] public section

/-!
# The minimum on a growing observation interval and its location
-/

noncomputable section
namespace Squeezing.ProductCost

open ChainOperators Mixed MixedNoise OAT CubicTime
open GraphCost (times best lower_best time_mem)
open Filter
open scoped Topology

variable {n : ℕ → ℕ} {ρ : ∀ k, ℝ → Op (n k+2)} {p a C : ℝ} {R t : ℕ → ℝ}

theorem clock_value (hp : 0 < p) (a : ℝ) :
    clock p a = 2*(3:ℝ)^(1/6:ℝ)/(|a| *p^(1/3:ℝ)) := by
  rw [clock,Optimal.angle,Real.div_rpow (by norm_num) (sq_nonneg _),
    ←Real.rpow_natCast_mul hp.le,show ((2:ℕ):ℝ)*(1/6) = 1/3 by norm_num]
  ring

theorem minimum_value (hp : 0 < p) :
    Optimal.minimum p = (3:ℝ)^(2/3:ℝ)/(2*p^(10/3:ℝ)) := by
  have hv := Optimal.minimum_eq hp
  rw [Optimal.angle,←Real.rpow_mul_natCast (by positivity),
    show (1/6:ℝ)*((4:ℕ):ℝ) = 2/3 by norm_num,
    Real.div_rpow (by norm_num) (sq_nonneg _),←Real.rpow_natCast_mul hp.le,
    show ((2:ℕ):ℝ)*(2/3) = 4/3 by norm_num] at hv
  rw [show (10/3:ℝ) = 4/3+((2:ℕ):ℝ) by norm_num,Real.rpow_add_natCast hp.ne']
  field_simp at hv ⊢
  linarith only [hv]

namespace Family

variable (h : Family ρ p a R)
include h

theorem best_le (C : ℝ) :
    ∀ᶠ k in atTop, ∀ t ∈ times (n k) C, best (ρ k) C ≤ cost (ρ k t) := by
  filter_upwards [h.finite,h.signal C] with k hk hp t ht
  apply csInf_le _ (Set.mem_image_of_mem _ ht)
  refine ⟨0,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  exact ((hk u hu.1).centered.cost_positive (hp u hu)).le

theorem minimum (hC : 0 < C) :
    Tendsto (fun k => scale (n k)^2 * best (ρ k) C) atTop (𝓝 (Optimal.minimum p)) := by
  have hm := Optimal.minimum_pos h.positive
  apply tendsto_order.2
  constructor
  · intro q hq
    obtain ⟨u,hu,hv⟩ := exists_between (max_lt hq hm)
    have hd := (div_lt_one hm).mpr hv
    filter_upwards [h.stability C hd] with k hk
    refine (lt_of_le_of_lt (le_max_left q 0) hu).trans_le (lower_best hC fun t ht => ?_)
    apply le_trans _ (hk t ht)
    exact le_of_eq_of_le (div_mul_cancel₀ _ hm.ne').symm
      (mul_le_mul_of_nonneg_left (barrier_min h.positive _)
        (div_nonneg ((le_max_right q 0).trans hu.le) hm.le))
  intro q hq
  filter_upwards [time_mem h.size hC (clock_pos h.positive h.coupling).le,h.best_le C,
    h.at_clock.1.eventually_lt_const hq] with k ht hb hh
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hb _ ht) (sq_nonneg _)) hh

theorem location (ht : ∀ᶠ k in atTop, t k ∈ times (n k) C)
    (hc : Tendsto (fun k => scale (n k)^2 * cost (ρ k (t k))) atTop (𝓝 (Optimal.minimum p))) :
    Tendsto (fun k => t k/scale (n k)) atTop (𝓝 (clock p a)) := by
  have hm := Optimal.minimum_pos h.positive
  have hb : Tendsto (fun k => barrier p (a*t k/2/scale (n k))) atTop
      (𝓝 (Optimal.minimum p)) := by
    apply tendsto_order.2
    constructor
    · intro q hq
      exact Eventually.of_forall fun _ => hq.trans_le (barrier_min h.positive _)
    intro q hq
    obtain ⟨u,hu,hv⟩ := exists_between (div_lt_one (hm.trans hq) |>.mpr hq)
    have hp := (div_pos hm (hm.trans hq)).trans hu
    have hi := (div_lt_iff₀ (hm.trans hq)).mp hu
    filter_upwards [ht,h.stability C hv,hc.eventually_lt_const hi] with k hk hh hc'
    exact lt_of_mul_lt_mul_left ((hh _ hk).trans_lt hc') hp.le
  have hs := ((hb.sub_const (Optimal.minimum p)).div_const (curvature p)).sqrt
  rw [sub_self,zero_div,Real.sqrt_zero] at hs
  have hh : Tendsto (fun k => |a*t k/2/scale (n k)|) atTop (𝓝 (Optimal.angle p)) := by
    apply PairNoise.close_limit tendsto_const_nhds hs
    filter_upwards with k
    rw [barrier,add_sub_cancel_left,mul_div_cancel_left₀ _ (curvature_pos h.positive).ne',
      Real.sqrt_sq_eq_abs]
  apply ((hh.const_mul 2).div_const |a|).congr'
  filter_upwards [ht] with k hk
  have := h.coupling
  rw [abs_div,abs_of_pos (scale_positive _),abs_div,abs_of_pos (by norm_num : 0 < (2:ℝ)),
    abs_mul,abs_of_nonneg hk.1]
  field_simp

/-- Every sequence achieving the best cost to leading order has the
same leading time, even if the exact minimizer is nonunique. -/
theorem minimizing (hC : 0 < C) (ht : ∀ᶠ k in atTop, t k ∈ times (n k) C)
    (hc : Tendsto (fun k => cost (ρ k (t k))/best (ρ k) C) atTop (𝓝 1)) :
    Tendsto (fun k => t k/scale (n k)) atTop (𝓝 (clock p a)) := by
  apply h.location ht
  have hm := h.minimum hC
  have hu := hm.mul hc
  rw [mul_one] at hu
  apply hu.congr'
  filter_upwards [hm.eventually_ne (Optimal.minimum_pos h.positive).ne'] with k hk
  rw [mul_assoc,mul_div_cancel₀ _ (right_ne_zero_of_mul hk)]

end Family
end Squeezing.ProductCost
