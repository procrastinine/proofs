import Kpz.Headline.TraceProfile
import Kpz.Headline.TracePoisson
import Kpz.Headline.TraceCharges
import Kpz.Headline.Profile

/-!
# Static tests for separating the exchange profile

The hypotheses on the row phases concern one signed product at a
time and one normalized probe. The conclusions concern every traceless
Hermitian charge. The frequency exclusion is simultaneous over all
positive widths, both for the limiting profile and at late finite
times.
-/

noncomputable section

open Real Matrix Filter MeasureTheory
open scoped Topology

namespace Kpz.Headline

open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate
open Kpz.Profile.UniformColour.Certificate.Reference
open Kpz.Profile.UniformColour.Certificate.Clock.Data
open Kpz.Profile.Scatter.Cell

variable {d : ℕ} [NeZero d] [NeZero (d-1)] {q₀ Q : Matrix (Fin d) (Fin d) ℂ}
    {L : ℝ}

namespace Static

variable {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω} {H : Clock.Data D d}
    {F : Ω → Fin (d-1) → ℝ × ℝ → ℂ} {C : Cutoff}

theorem Isometry.green (h : Isometry D F Q) (hl : 0 ≤ L)
    (hp : ∀ t, Measurable (D.p t)) (hs : ScaleLaw D) (hc : Clock.UnitCost D)
    (hz : ∀ᵐ y ∂D.ν, D.p 0 y ≠ 0)
    (hm : ∀ i, Measurable (fun z : Ω × (ℝ × ℝ) => F z.1 i z.2))
    (hu : ∀ y i z, ‖F y i z‖ = 1) (hg : Gram D F L)
    (h₀ : WeakStrip D F (fun e y => |coordinate (stripWeight C d 0) F e y-D.p 0 y|))
    (h₁ : WeakStrip D F (fun e y => |coordinate (stripWeight C d 1) F e y-H.r e 0 y|))
    (x : ℝ) :
    Nonempty (H.Green (Kpz.Profile.classicalPhase Q C) x) := by
  have hd : 1 ≤ d := NeZero.one_le
  let b := (uniform_bounds C hd).choose_spec
  have hw : ∀ᶠ e : ℝ in 𝓝[>] 0, Window C d (uniform_bounds C hd).choose e (4/e) := by
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))] with e he hu'
    exact classical_window b he hu'
  refine Green.of_sources (X := Kpz.Profile.Sample (Mark d)) hd
    (zero_le_one.trans b.one) hl hp hs hc hz (hw.mono fun _ he => weights he)
    hm hu hg h₀ h₁ ?_
  intro t _
  filter_upwards [hw] with e he
  exact h.products hm hu he x t

end Static

open Static

variable {C w : ℝ → ℝ} {S : ℕ → Type*} [∀ m, MeasurableSpace (S m)]
    {D : ∀ m, Cut (S m)} {Z : ℝ → ℝ → ℝ}
    {F : S d → Fin (d-1) → ℝ × ℝ → ℂ} {H : Clock.Data (D d) d}

theorem exchange_static_separation (hd : 10 ^ 250 ≤ d)
    (h₀ : q₀ᴴ = q₀) (hn₀ : q₀ ≠ 0) (ht₀ : trace q₀ = 0)
    (hr : ReferenceHeights C w) (hi : 0 ≤ C (7*C 0/5)) (he : Effective D Z)
    (hz : ∀ y, y = 0 ∨ y = 7*C 0/5 →
      Tendsto (fun u => Z u y) (𝓝[>] 0) (𝓝 (C y)))
    (hp : ∀ᵐ y ∂(D d).ν, (D d).p 0 y ≠ 0)
    (hm : ∀ i, Measurable (fun z : S d × (ℝ × ℝ) => F z.1 i z.2))
    (hu : ∀ y i z, ‖F y i z‖ = 1)
    (h : Static.Isometry (D d) F (Kpz.Profile.Cut.normalizedProbe q₀))
    (hl : 0 ≤ L) (hg : Gram (D d) F L)
    (ha : WeakStrip (D d) F
      (fun e y => |coordinate (stripWeight smoothCutoff d 0) F e y-(D d).p 0 y|))
    (hb : WeakStrip (D d) F
      (fun e y => |coordinate (stripWeight smoothCutoff d 1) F e y-H.r e 0 y|)) :
    ∀ q : Matrix (Fin d) (Fin d) ℂ, qᴴ = q → q ≠ 0 → trace q = 0 →
      Distinct q w ∧ Excludes q w ∧
      ∀ᶠ N : ℝ in atTop, ∀ n : ℕ, 128*N^3 ≤ n → BandGap (finiteRescaled q n N) w := by
  have hdim : Large d := Threshold.of_nat hd
  have hd' : 2 ≤ d := by exact_mod_cast (show (2:ℝ) ≤ d by linarith only [hdim.ten])
  apply swap_chain_profile.all_from_one hd' h₀ hn₀ ht₀
  refine (exchange_green_separation hd h₀ hn₀ ht₀ hr hi he hz ?_).1
  intro y _
  exact ⟨H,h.green hl (he.measurable d hdim) (he.scale d hdim)
    (he.cost d hdim) hp hm hu hg ha hb y⟩

end Kpz.Headline
