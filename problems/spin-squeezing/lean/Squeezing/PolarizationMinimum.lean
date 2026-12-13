module

public import Squeezing.PolarizationProtocol

@[expose] public section

/-!
# The minimum on a growing time window, including nonvanishing costs
-/

noncomputable section
namespace Squeezing.Polarization
open ChainOperators Mixed MixedNoise OAT CubicTime PairNoise
open GraphCost (compactness particles_top)
open Filter
open scoped Topology

open GraphCost (times best clock uniform window_bound)
variable {n : ℕ → ℕ} {ρ : ∀ k, ℝ → Op (n k+2)} {p t R : ℕ → ℝ} {a b C : ℝ}

namespace Protocol

variable (h : Protocol ρ p a R) (hr : Regime n p R)
include h hr

theorem signal (C : ℝ) : ∀ᶠ k in atTop, ∀ t ∈ times (n k) C, magnetization (ρ k t) ≠ 0 := by
  apply uniform
  intro φ hφ t ht
  have hx : ∀ᶠ k in atTop, t k ∈ times ((n ∘ φ) k) C := Eventually.of_forall ht
  exact ((h.comp hφ).reading (t:=t) (hx.mono fun _ hk => hk.1)).uniform_signal
    (hr.comp hφ) (window_bound a hx)

theorem law (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ t ∈ times (n k) C, let g := gain (coordinate (n k) (p k) (a*t/2));
      |(factor (n k) (p k)*cost (ρ k t))⁻¹ - g| < ε ∧
      |(factor (n k) (p k)*trialCost (ρ k t))⁻¹ - g| < ε := by
  apply uniform
  intro φ hφ t ht
  have hx : ∀ᶠ k in atTop, t k ∈ times ((n ∘ φ) k) C := Eventually.of_forall ht
  have hh := (h.comp hφ).reading (t:=t) (hx.mono fun _ hk => hk.1)
  obtain ⟨hc,ht'⟩ := hh.uniform_law (hr.comp hφ) (window_bound a hx)
  simpa only [Real.dist_eq,sub_zero,Function.comp_apply] using!
    (Metric.tendsto_nhds.mp hc ε hε).and (Metric.tendsto_nhds.mp ht' ε hε)

theorem attained (hC : 0 < C) :
    ∀ᶠ k in atTop, ∃ t ∈ times (n k) C,
      cost (ρ k t) = best (ρ k) C ∧ Witness (ρ k t) (best (ρ k) C) := by
  filter_upwards [h.finite,h.signal hr C] with k hk hu
  exact ProductCost.attained hC (h.continuous k) (fun t ht => (hk t ht.1).centered) hu

theorem best_le (C : ℝ) :
    ∀ᶠ k in atTop, ∀ t ∈ times (n k) C, best (ρ k) C ≤ cost (ρ k t) := by
  filter_upwards [h.finite,h.signal hr C] with k hk hp t ht
  apply csInf_le _ (Set.mem_image_of_mem _ ht)
  refine ⟨0,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  exact ((hk _ hu.1).centered.cost_positive (hp u hu)).le

theorem lower (C : ℝ) (hq : 0 < b) (hu : b < Optimal.minimum 1) :
    ∀ᶠ k in atTop, ∀ t ∈ times (n k) C, b < factor (n k) (p k)*cost (ρ k t) := by
  apply uniform
  intro φ hφ t ht
  have hx : ∀ᶠ k in atTop, t k ∈ times ((n ∘ φ) k) C := Eventually.of_forall ht
  exact ((h.comp hφ).reading (t:=t) (hx.mono fun _ hk => hk.1)).lower
    (hr.comp hφ) (window_bound a hx) hq hu

theorem minimum (hC : 0 < C) :
    Tendsto (fun k => factor (n k) (p k)*best (ρ k) C) atTop (𝓝 (Optimal.minimum 1)) := by
  have hm := Optimal.minimum_pos zero_lt_one
  apply tendsto_order.2
  constructor
  · intro q hq
    obtain ⟨u,hu,hv⟩ := exists_between (max_lt hq hm)
    filter_upwards [h.lower hr C ((le_max_right _ _).trans_lt hu) hv,h.attained hr hC]
      with k hk ht
    obtain ⟨t,ht,he,_⟩ := ht
    rw [←he]
    exact ((le_max_left _ _).trans_lt hu).trans (hk _ ht)
  intro q hq
  filter_upwards [h.in_window hr.growth hC,h.best_le hr C,
    (h.at_clock hr).1.eventually_lt_const hq] with k ht hb hh
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hb _ ht) (sq_nonneg _)) hh

theorem minimizing (hC : 0 < C) (ht : ∀ᶠ k in atTop, t k ∈ times (n k) C)
    (hc : Tendsto (fun k => cost (ρ k (t k))/best (ρ k) C) atTop (𝓝 1)) :
    Tendsto (fun k => t k/duration (n k) (p k)) atTop (𝓝 (clock a)) := by
  have hh := h.reading (t:=t) (ht.mono fun _ hk => hk.1)
  have hm := h.minimum hr hC
  have he := hm.mul hc
  rw [mul_one] at he
  have hx := hh.location hr (window_bound a ht) (he.congr'
    ((hm.eventually_ne (Optimal.minimum_pos zero_lt_one).ne').mono fun k hk => by
      rw [mul_assoc,mul_div_cancel₀ _ (right_ne_zero_of_mul hk)]))
  apply ((hx.const_mul 2).div_const |a|).congr'
  filter_upwards [ht,h.positive] with k hk hp
  have := h.coupling
  have hn := size_pos (n k)
  have hr' := rad_pos (n k) hp
  rw [coordinate,abs_mul,abs_of_pos hr',abs_div,abs_of_pos (Real.sqrt_pos.mpr hn),
    abs_div,abs_of_pos (by norm_num : 0 < (2:ℝ)),abs_mul,abs_of_nonneg hk.1,duration]
  field_simp

end Protocol

end Squeezing.Polarization
