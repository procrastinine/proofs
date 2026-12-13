module

public import Squeezing.PolarizationSmallSignal

@[expose] public section

/-!
# No assumption on the rate at which the initial signal decays
-/

noncomputable section
namespace Squeezing.Polarization
open ChainOperators Mixed MixedNoise OAT CubicTime PairNoise
open GraphCost (compactness particles_top)
open Filter
open scoped Topology

open GraphCost (times best clock uniform window_bound)
variable {n : ℕ → ℕ} {ρ : ∀ k, ℝ → Op (n k+2)} {p t R : ℕ → ℝ} {a b C : ℝ}

theorem signal_top (hn : Tendsto n atTop atTop)
    (hs : Tendsto (fun k => scaledInput (n k) (p k)) atTop atTop) :
    Tendsto (fun k => p k*Real.sqrt (particles (n k))) atTop atTop := by
  have hw := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/10)).comp (particles_top hn)
  apply (hs.atTop_mul_atTop₀ hw).congr
  intro k
  rw [scaledInput,Function.comp_apply,mul_assoc,←Real.rpow_add (size_pos _),
    show (1/5:ℝ)+3/10=1/2 by norm_num,Real.sqrt_eq_rpow]

theorem LogBound.forces (h : LogBound n p R) (hp : ∀ᶠ k in atTop, 0 < p k)
    (ht : Tendsto (fun k => p k*Real.sqrt (particles (n k))+R k) atTop atTop) :
    Tendsto (fun k => p k*Real.sqrt (particles (n k))) atTop atTop := by
  obtain ⟨A,B,hA,_,he⟩ := h
  apply tendsto_atTop.mpr
  intro L
  filter_upwards [hp,he,ht.eventually (eventually_gt_atTop (L+A*price B L))] with k hk hv hh
  exact le_of_not_ge fun hu => hh.not_ge (add_le_add hu (hv.2.trans
    (mul_le_mul_of_nonneg_left (price_mono _ (by positivity) hu) hA.le)))

namespace Protocol

variable (h : Protocol ρ p a R) (hl : LogBound n p R)
include h hl

theorem required (hv : Squeezes ρ (fun k => C*Real.sqrt (particles (n k)))) :
    Tendsto (fun k => scaledInput (n k) (p k)) atTop atTop := by
  obtain ⟨t,ht,h₁⟩ := hv
  have hx : ∀ᶠ k in atTop, t k ∈ times (n k) C := ht
  have hh := h.reading (t:=t) (hx.mono fun _ hk => hk.1)
  have hu : ∀ᶠ k in atTop, 0 ≤ R k := by
    obtain ⟨_,_,_,_,he⟩ := hl
    exact he.mono fun _ hk => hk.1
  have hg := hl.forces h.positive (hh.unbounded h₁ hu (window_bound a hx))
  exact h.necessary (hl.regime hg) hx h₁

theorem decide (hC : 0 < C) :
    Squeezes ρ (fun k => C*Real.sqrt (particles (n k))) ↔
      Tendsto (fun k => scaledInput (n k) (p k)) atTop atTop :=
  ⟨h.required hl,fun hs => (h.window_iff (hl.regime (signal_top h.size hs)) hC).mpr hs⟩

theorem decide_early (hC : 0 < C) :
    Squeezes ρ (fun k => C*boundaryTime (n k)) ↔
      Tendsto (fun k => scaledInput (n k) (p k)) atTop atTop :=
  ⟨fun hv => h.required hl (hv.mono (boundary_inside h.size C zero_lt_one)),
    fun hs => h.before_boundary (hl.regime (signal_top h.size hs)) hs hC⟩

end Protocol

end Squeezing.Polarization
