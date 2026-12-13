module

public import Squeezing.GraphCostFamily

@[expose] public section

/-!
# The optimal cost on growing time windows

We take the infimum over every real time in the interval. No regularity
of the family as a function of time is needed.
-/

noncomputable section
namespace Squeezing.GraphCost

open ChainOperators Mixed MixedNoise OAT CubicTime PairNoise
open Filter
open scoped Topology

variable {n : ℕ → ℕ} {ρ : ∀ k, ℝ → Op (n k+2)} {a C : ℝ} {R t : ℕ → ℝ}

theorem lower_best {n : ℕ} {ρ : ℝ → Op (n+2)} (hC : 0 < C) {q : ℝ}
    (h : ∀ t ∈ times n C, q ≤ scale n^2 * cost (ρ t)) :
    q ≤ scale n^2 * best ρ C := by
  have hn := scale_positive n
  rw [←div_le_iff₀' (by positivity)]
  apply le_csInf (Set.image_nonempty.mpr (Set.nonempty_Icc.mpr (by positivity)))
  rintro _ ⟨t,ht,rfl⟩
  exact (div_le_iff₀' (by positivity)).mpr (h t ht)

namespace Family

variable {κ : ℝ} (h : Family ρ a R κ)
include h

theorem best_le (C : ℝ) :
    ∀ᶠ k in atTop, ∀ t ∈ times (n k) C, best (ρ k) C ≤ cost (ρ k t) := by
  filter_upwards [h.finite,h.signal C] with k hk hp t ht
  apply csInf_le _ (Set.mem_image_of_mem _ ht)
  refine ⟨0,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  exact ((hk u hu.1).centered.cost_positive (hp u hu)).le

theorem uniform_lower (C : ℝ) (hR : Sharp n R) {q : ℝ} (hq : q < Optimal.minimum 1) :
    ∀ᶠ k in atTop, ∀ t ∈ times (n k) C, q ≤ scale (n k)^2 * cost (ρ k t) := by
  apply uniform
  intro φ hφ t ht
  have ht' : ∀ᶠ k in atTop, t k ∈ times ((n ∘ φ) k) C := Eventually.of_forall ht
  exact ((h.comp hφ).sample ht').sharp_lower (window_bound a ht') (hR.comp hφ) hq

theorem at_clock (hR : Sharp n R) :
    Tendsto (fun k => scale (n k)^2 * cost (ρ k (clock a*scale (n k)))) atTop
      (𝓝 (Optimal.minimum 1)) ∧
    Tendsto (fun k => scale (n k)^2 * trialCost (ρ k (clock a*scale (n k)))) atTop
      (𝓝 (Optimal.minimum 1)) := by
  have hp := clock_pos h.coupling
  have ht := h.sequence (t:=fun k => clock a*scale (n k)) (Eventually.of_forall fun _ =>
    (mul_pos hp (scale_positive _)).le)
  have hh := ht.cubic hR (div_ne_zero (mul_ne_zero h.coupling hp.ne') (by norm_num))
    (cubic_time n a (clock a))
  have he : |a*clock a/2| = Optimal.angle 1 := by
    have := h.coupling
    rw [abs_div,abs_of_pos (by norm_num : 0 < (2:ℝ)),abs_mul,abs_of_pos hp,clock]
    field_simp
  have hu : shape (a*clock a/2) = Optimal.minimum 1 := by
    rw [←shape_optimum,←he]
    simp only [shape,Even.pow_abs (by decide : Even (4:ℕ)),sq_abs]
  rwa [hu] at hh

theorem minimum (hC : 0 < C) (hR : Sharp n R) :
    Tendsto (fun k => scale (n k)^2 * best (ρ k) C) atTop (𝓝 (Optimal.minimum 1)) := by
  apply tendsto_order.2
  constructor
  · intro q hq
    obtain ⟨u,hu,hv⟩ := exists_between hq
    filter_upwards [h.uniform_lower C hR hv] with k hk
    exact hu.trans_le (lower_best hC hk)
  intro q hq
  filter_upwards [time_mem h.size hC (clock_pos h.coupling).le,h.best_le C,
    (h.at_clock hR).1.eventually_lt_const hq] with k ht hb hh
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hb _ ht) (sq_nonneg _)) hh

theorem minimizing (hC : 0 < C) (hR : Sharp n R) (ht : ∀ᶠ k in atTop, t k ∈ times (n k) C)
    (hc : Tendsto (fun k => cost (ρ k (t k))/best (ρ k) C) atTop (𝓝 1)) :
    Tendsto (fun k => t k/scale (n k)) atTop (𝓝 (clock a)) := by
  have hm := h.minimum hC hR
  have hs : Tendsto (fun k => scale (n k)^2 * cost (ρ k (t k))) atTop
      (𝓝 (Optimal.minimum 1)) := by
    have hu := hm.mul hc
    rw [mul_one] at hu
    apply hu.congr'
    filter_upwards [hm.eventually_ne (Optimal.minimum_pos zero_lt_one).ne'] with k hk
    rw [mul_assoc,mul_div_cancel₀ _ (right_ne_zero_of_mul hk)]
  have hv := ((h.sample ht).optimizer (window_bound a ht) hR hs).const_mul 2 |>.div_const |a|
  apply hv.congr'
  filter_upwards [ht] with k hk
  have := h.coupling
  rw [abs_div,abs_of_pos (by norm_num : 0 < (2:ℝ)),abs_mul,abs_of_nonneg hk.1]
  field_simp

theorem critical_lower (C : ℝ) (hR : Critical n R) :
    ∃ q : ℝ, 0 < q ∧ ∀ᶠ k in atTop, ∀ t ∈ times (n k) C, q ≤ scale (n k)^2 * cost (ρ k t) := by
  by_contra! hf
  have hu (m : ℕ) : ∃ k, m ≤ k ∧ ∃ t ∈ times (n k) C,
      scale (n k)^2 * cost (ρ k t) < 1/((m:ℝ)+1) :=
    frequently_atTop.mp (hf _ (by positivity)) m
  choose φ hφ t ht hc using hu
  have hp : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  have ht' : ∀ᶠ k in atTop, t k ∈ times ((n ∘ φ) k) C := Eventually.of_forall ht
  have hh := (h.comp hp).sample ht'
  apply hh.no_faster (window_bound a ht') (hR.comp hp)
  apply squeeze_zero' _ (Eventually.of_forall fun k => (hc k).le)
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [hh.centered,hh.signal_bounded (window_bound a ht')] with k hk hs
  exact mul_nonneg (sq_nonneg _) (hk.cost_positive hs).le

theorem critical (hC : 0 < C) (hR : Critical n R) :
    ∃ q D : ℝ, 0 < q ∧ 0 < D ∧ ∀ᶠ k in atTop,
      q ≤ scale (n k)^2 * best (ρ k) C ∧ scale (n k)^2 * best (ρ k) C ≤ D := by
  obtain ⟨q,hq,hl⟩ := h.critical_lower C hR
  have hu := cubic_time n a 1
  simp only [one_mul,mul_one] at hu
  obtain ⟨D,hD,hh⟩ := (h.sequence (t:=fun k => scale (n k))
    (Eventually.of_forall fun _ => (scale_positive _).le)).critical_upper hR
      (div_ne_zero h.coupling (by norm_num)) hu
  refine ⟨q,D,hq,hD,?_⟩
  filter_upwards [hl,hh,h.best_le C,time_mem h.size hC zero_le_one] with k hk hv hb ht
  rw [one_mul] at ht
  exact ⟨lower_best hC hk,(mul_le_mul_of_nonneg_left (hb _ ht) (sq_nonneg _)).trans hv⟩

end Family
end Squeezing.GraphCost
