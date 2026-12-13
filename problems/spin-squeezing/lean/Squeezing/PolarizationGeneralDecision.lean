module

public import Squeezing.PolarizationWeakLimit

@[expose] public section

/-!
# The fifth-root transition for growing microscopic errors
-/

noncomputable section
namespace Squeezing.Polarization
open ChainOperators Mixed MixedNoise OAT CubicTime PairNoise
open GraphCost (compactness particles_top)
open Filter
open scoped Topology

open GraphCost (times best clock uniform window_bound)
variable {n : ℕ → ℕ} {ρ : ∀ k, ℝ → Op (n k+2)} {p t R : ℕ → ℝ} {a b C : ℝ}

theorem Tenth.regime (h : Tenth n R) (hn : Tendsto n atTop atTop)
    (hp : ∀ᶠ k in atTop, 0 < p k) (hb : 0 < b)
    (hl : ∀ᶠ k in atTop, b ≤ scaledInput (n k) (p k)) :
    Regime n p R := by
  have hw := Real.rpow_pos_of_pos hb (1/3:ℝ)
  have hu := h.2.div_const (b^(1/3:ℝ))
  rw [zero_div] at hu
  refine ⟨radius_grows hn hl hb hp,squeeze_zero' ?_ ?_ hu⟩
  · filter_upwards [hp,h.1] with k hk hr
    exact div_nonneg hr (rad_pos _ hk).le
  filter_upwards [hp,h.1,hl] with k hk hr he
  rw [div_div,rad_input _ hk.le,mul_comm _ (b^(1/3:ℝ))]
  exact div_le_div_of_nonneg_left hr (mul_pos hw (Real.rpow_pos_of_pos (size_pos _) _))
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hb.le he (by norm_num))
      (Real.rpow_nonneg (size_pos _).le _))

theorem Tenth.above (h : Tenth n R) (hn : Tendsto n atTop atTop)
    (hp : ∀ᶠ k in atTop, 0 < p k)
    (hl : Tendsto (fun k => scaledInput (n k) (p k)) atTop atTop) :
    Regime n p R := h.regime hn hp zero_lt_one (hl.eventually (eventually_ge_atTop _))

theorem Tenth.edge (h : Tenth n R) (hn : Tendsto n atTop atTop)
    (hp : ∀ᶠ k in atTop, 0 < p k)
    (hl : Tendsto (fun k => scaledInput (n k) (p k)) atTop (𝓝 b)) (hb : 0 < b) :
    Regime n p R := h.regime hn hp (half_pos hb) (hl.eventually_const_le (half_lt_self hb))

def Score (ρ : ∀ k, ℝ → Op (n k+2)) (p : ℕ → ℝ) :=
  ∀ᶠ k in atTop, ∀ t : ℝ, magnetization (ρ k t)^2 ≤ p k^2 * spinDet (ρ k t)

namespace Protocol

variable (h : Protocol ρ p a R) (hs : Score ρ p)
include h hs

theorem low (hr : TenthBound n R) (C : ℝ)
    (hp : Tendsto (fun k => scaledInput (n k) (p k)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ t ∈ times (n k) C, GainBound (ρ k t) ε := by
  apply uniform
  intro φ hφ u hu
  have ht : ∀ᶠ k in atTop, u k ∈ times ((n ∘ φ) k) C := Eventually.of_forall hu
  have hh := (h.comp hφ).reading (t:=u) (ht.mono fun _ hk => hk.1)
  exact hh.weak_limit ((hφ.eventually hs).mono fun k hk => hk (u k)) (hr.comp hφ)
    (window_bound a ht) (hp.comp hφ) hε

theorem forced (hr : Tenth n R) (hg : Squeezes ρ (fun k => C*Real.sqrt (particles (n k)))) :
    Tendsto (fun k => scaledInput (n k) (p k)) atTop atTop := by
  obtain ⟨t,ht,hv⟩ := hg
  apply tendsto_atTop.mpr
  intro B
  apply by_contradiction
  intro hf
  have hi : ∃ᶠ k in atTop, scaledInput (n k) (p k) ∈ Set.Icc 0 B := by
    have he : ∃ᶠ k in atTop, ¬ B ≤ scaledInput (n k) (p k) := not_eventually.mp hf
    exact (he.and_eventually h.positive).mono fun k hk =>
      ⟨(input_pos _ hk.2).le,(lt_of_not_ge hk.1).le⟩
  obtain ⟨x,hx,φ,hφ,hl⟩ := isCompact_Icc.tendsto_subseq' hi
  have hφ' := hφ.tendsto_atTop
  have hi' := h.comp hφ'
  have ht' : ∀ᶠ k in atTop, (t ∘ φ) k ∈ times ((n ∘ φ) k) C := hφ'.eventually ht
  have hx' : Vanishing (fun k => ρ (φ k) ((t ∘ φ) k)) := by
    obtain ⟨q,hq,hq'⟩ := hv
    exact ⟨q ∘ φ,hq.comp hφ',hφ'.eventually hq'⟩
  rcases hx.1.eq_or_lt with h0|h0
  · subst x
    have hh := hi'.reading (t:=t ∘ φ) (ht'.mono fun _ hk => hk.1)
    exact hh.no_gain ((hφ'.eventually hs).mono fun k hk => hk (t (φ k)))
      (hr.bounded.comp hφ') (window_bound a ht') hl hx'
  have hd := hi'.necessary ((hr.comp hφ').edge hi'.size hi'.positive hl h0) ht' hx'
  obtain ⟨k,h₁,h₂⟩ := ((hl.eventually_lt_const (lt_add_one x)).and
    (hd.eventually (eventually_ge_atTop (x+1)))).exists
  exact h₁.not_ge h₂

theorem scored_decision (hr : Tenth n R) (hC : 0 < C) :
    let test := Tendsto (fun k => scaledInput (n k) (p k)) atTop atTop
    (Squeezes ρ (fun k => C*Real.sqrt (particles (n k))) ↔ test) ∧
    (Squeezes ρ (fun k => C*boundaryTime (n k)) ↔ test) := by
  refine ⟨⟨h.forced hs hr,fun hu => (h.window_iff (hr.above h.size h.positive hu) hC).mpr hu⟩,
    ⟨fun hg => h.forced hs hr (hg.mono (boundary_inside h.size C zero_lt_one)),?_⟩⟩
  exact fun hu => h.before_boundary (hr.above h.size h.positive hu) hu hC

end Protocol

end Squeezing.Polarization
