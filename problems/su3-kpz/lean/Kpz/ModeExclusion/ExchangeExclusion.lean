import Kpz.ModeExclusion.ExchangeDecay
import Kpz.ModeExclusion.CumulantExclusion

/-!
# Exchange spins cannot have the counting laws of independent growth modes

The comparison only uses fixed positive lags and two spatial blocks.
The lower bound is unconditional and does not presume a joint limiting field.
-/

noncomputable section
open Matrix Filter Topology Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Fibre Kpz.Setting
open Kpz.LaxFamily MeasureTheory Kpz.Profile

namespace Kpz.ModeExclusion.Microscopic

variable {d a : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
    {Ω Ψ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ψ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Ψ}
    {B : Process Ψ} {Y : ι → Process Ω} {α : ι → ℝ}

theorem exchange_cumulant (ha₁ : 1 ≤ a) (ha : a < d)
    (hh : qᴴ = q) (ht : trace q = 0) (hn : chi q = 1)
    {b : ℝ} (hb : b < exchangeFloor d a) :
    ∀ᶠ T in atTop, ∀ᶠ M in atTop, ∀ᶠ N in atTop,
      b ≤ lagAverage (sampled q N) T M := by
  have hd : 2 ≤ d := by omega
  have h₀ : q ≠ 0 := by rintro rfl; simp [chi] at hn
  obtain ⟨G,hg,_⟩ := exchange_limit hd hh h₀ ht
  exact ordered_cumulant ha₁ ha hg hh h₀ ht hn (hg.response_vanishes hd hh h₀ ht) hb

theorem exchange_gap [Countable ι] (ha₁ : 1 ≤ a) (ha : a < d)
    (hh : qᴴ = q) (ht : trace q = 0) (hn : chi q = 1)
    (hs : Summable fun i => α i^2) (hy : ∀ i, GrowthMode μ (Y i))
    (hi : IndependentSum μ Y α ν B) {b : ℝ} (hb : b < exchangeFloor d a) :
    ∀ᶠ T in atTop, ∀ᶠ M in atTop, ∀ᶠ N in atTop,
      b ≤ lagAverage (sampled q N) T M - sumTest (statistic ν B) T M := by
  let ε := (exchangeFloor d a - b)/2
  have hε : 0 < ε := by unfold ε; linarith
  have hu := hi.nonpositive hs (fun i => (hy i).stationary) (fun i => (hy i).upper)
  have hl := exchange_cumulant ha₁ ha hh ht hn (show b+ε < exchangeFloor d a by unfold ε; linarith)
  filter_upwards [hl,hu ε hε] with T hT huT
  filter_upwards [hT,huT] with M hM huM
  filter_upwards [hM] with N hN
  linarith

theorem exchange_exclusion [Countable ι] (hd : 2 ≤ d)
    (hh : qᴴ = q) (ht : trace q = 0) (hn : chi q = 1)
    (hs : Summable fun i => α i^2) (hy : ∀ i, GrowthMode μ (Y i))
    (hi : IndependentSum μ Y α ν B) :
    ¬ MatchesCounts q (statistic ν B) := by
  have h₀ : q ≠ 0 := by rintro rfl; simp [chi] at hn
  obtain ⟨G,hg,_⟩ := exchange_limit hd hh h₀ ht
  exact counts_exclusion hg hd hh h₀ ht hn (hg.response_vanishes hd hh h₀ ht) hs hy hi

theorem exchange_kpz [Countable ι] (hd : 2 ≤ d)
    (hh : qᴴ = q) (ht : trace q = 0) (hn : chi q = 1)
    (hs : Summable fun i => α i^2)
    {k : ι → Kernel} {L w : ι → ℝ} (hL : ∀ i, 0 < L i)
    (h : ∀ i, Stationary μ (Y i) 1) (hg : ∀ i, GaussianSnapshot μ (Y i))
    (hc : ∀ i, HeightControl μ (Y i)) (hu : ∀ i, UnitLaw (k i))
    (hp : ∀ i, ∀ t, 0 < t → ∀ x y : ℝ, quadratic μ (Y i) t x y =
      k i (L i*t^(2/3:ℝ))⁻¹ ((x-y-w i*t)*(L i*t^(2/3:ℝ))⁻¹))
    (hi : IndependentSum μ Y α ν B) :
    ¬ MatchesCounts q (statistic ν B) :=
  exchange_exclusion hd hh ht hn hs
    (fun i => growth_of_kpz (w i) (hL i) (h i) (hg i) (hc i) (hu i) (hp i)) hi

end Kpz.ModeExclusion.Microscopic
