module

public import Squeezing.PolarizationThreshold

@[expose] public section

/-!
# The fifth-root test for operational spin squeezing
-/

noncomputable section
namespace Squeezing.Polarization
open ChainOperators Mixed MixedNoise OAT CubicTime PairNoise
open GraphCost (compactness particles_top)
open Filter
open scoped Topology

open GraphCost (times best clock uniform window_bound)
variable {n : ℕ → ℕ} {ρ : ∀ k, ℝ → Op (n k+2)} {p t R : ℕ → ℝ} {a b C : ℝ}

/-- Both the readout time and the transverse spin axis may be chosen at
each size. The witness uses the mean in that very state. -/
def Squeezes {n : ℕ → ℕ} (ρ : ∀ k, ℝ → Op (n k+2)) (T : ℕ → ℝ) :=
  ∃ t : ℕ → ℝ, (∀ᶠ k in atTop, t k ∈ Set.Icc 0 (T k)) ∧
    Vanishing (fun k => ρ k (t k))

theorem Squeezes.mono {T V : ℕ → ℝ} (h : Squeezes ρ T) (he : ∀ᶠ k in atTop, T k ≤ V k) :
    Squeezes ρ V := by
  obtain ⟨t,ht,hv⟩ := h
  exact ⟨t,(ht.and he).mono (fun _ hk => ⟨hk.1.1,hk.1.2.trans hk.2⟩),hv⟩

theorem boundary_inside (hn : Tendsto n atTop atTop) (C : ℝ) {B : ℝ} (hB : 0 < B) :
    ∀ᶠ k in atTop, C*boundaryTime (n k) ≤ B*Real.sqrt (particles (n k)) := by
  have he := (boundary_early hn).const_mul C
  rw [mul_zero] at he
  filter_upwards [he.eventually_lt_const hB] with k hk
  rw [←mul_div_assoc] at hk
  exact (div_le_iff₀ (Real.sqrt_pos.mpr (size_pos _))).mp hk.le

namespace Protocol

variable (h : Protocol ρ p a R) (hr : Regime n p R)
include h hr

theorem necessary (ht : ∀ᶠ k in atTop, t k ∈ times (n k) C)
    (hv : Vanishing (fun k => ρ k (t k))) :
    Tendsto (fun k => scaledInput (n k) (p k)) atTop atTop := by
  have hh := h.reading (t:=t) (ht.mono fun _ hk => hk.1)
  obtain ⟨hs,he⟩ := (vanishing_iff hh.centered).mp hv
  rw [←factor_top h.positive]
  have hm := Optimal.minimum_pos zero_lt_one
  have hb := half_pos hm
  have hl := hh.lower hr (window_bound a ht) hb (half_lt_self hm)
  apply tendsto_atTop.mpr
  intro L
  have hx := he.const_mul L
  rw [mul_zero] at hx
  filter_upwards [hh.centered,h.positive,hs,hl,hx.eventually_lt_const hb]
    with k hk hp hs' hl' he'
  have hd := factor_pos (n k) hp
  exact le_of_mul_le_mul_right (he'.le.trans (hl'.le.trans (mul_le_mul_of_nonneg_left
    (hk.cost_bounds hs').2 hd.le))) (hk.trial_positive hs')

theorem clock_gain (hs : Tendsto (fun k => scaledInput (n k) (p k)) atTop atTop) :
    Vanishing (fun k => ρ k (clock a*duration (n k) (p k))) := by
  obtain ⟨_,hc,hw⟩ := h.at_clock hr
  refine ⟨_,?_,hw⟩
  apply (hc.div_atTop ((factor_top h.positive).mpr hs)).congr'
  filter_upwards [h.positive] with k hk
  rw [mul_div_cancel_left₀ _ (factor_pos _ hk).ne']

theorem before_boundary (hs : Tendsto (fun k => scaledInput (n k) (p k)) atTop atTop)
    (hC : 0 < C) : Squeezes ρ (fun k => C*boundaryTime (n k)) := by
  refine ⟨_,?_,h.clock_gain hr hs⟩
  have hv := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp hs).inv_tendsto_atTop
  have he := hv.const_mul (clock a)
  rw [mul_zero] at he
  filter_upwards [h.positive,he.eventually_lt_const hC] with k hk ht
  refine ⟨(mul_pos (GraphCost.clock_pos h.coupling) (duration_pos _ hk)).le,?_⟩
  rw [←div_le_iff₀ (boundary_pos _),mul_div_assoc,duration_boundary _ hk]
  exact ht.le

theorem window_iff (hC : 0 < C) :
    Squeezes ρ (fun k => C*Real.sqrt (particles (n k))) ↔
      Tendsto (fun k => scaledInput (n k) (p k)) atTop atTop := by
  constructor
  · rintro ⟨t,ht,hv⟩
    exact h.necessary hr (C:=C) ht hv
  exact fun hs => ⟨_,h.in_window hr.growth hC,h.clock_gain hr hs⟩

theorem boundary_iff (hC : 0 < C) :
    Squeezes ρ (fun k => C*boundaryTime (n k)) ↔
      Tendsto (fun k => scaledInput (n k) (p k)) atTop atTop :=
  ⟨fun hv => (h.window_iff hr zero_lt_one).mp
    (hv.mono (boundary_inside h.size C zero_lt_one)),fun hs => h.before_boundary hr hs hC⟩

end Protocol

end Squeezing.Polarization
