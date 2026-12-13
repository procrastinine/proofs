import Kpz.Headline.TraceStatic
import Kpz.Headline.TraceWeak

/-!
# Static separation from a local limit of the rows

A single normalized probe on a common spectral space suffices. The
limit assumption tests finite products only between two strictly
positive momentum radii. Its consequences apply to all traceless
Hermitian charges and every positive rescaling of the reference curve.
-/

noncomputable section

open Real Matrix Filter MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory

namespace Kpz.Headline
open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate
open Kpz.Profile.UniformColour.Certificate.Reference
open Kpz.Profile.UniformColour.Certificate.Clock.Data
open Kpz.Profile.Scatter.Cell Static

variable {d : ℕ} [NeZero d] [NeZero (d-1)] {q₀ : Matrix (Fin d) (Fin d) ℂ}
    {n : ℕ} {A : Kpz.LaxFamily.Setting n d} {hA : Kpz.LaxFamily.IsDefiningSU A}
    {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
    {J : Kpz.Profile.Cut.JointRows hA q₀ (Kpz.Profile.Cut.normalizedProbe q₀) κ}
    {W : Filter ℝ} [NeBot W]
    {C w : ℝ → ℝ} {S : ℕ → Type*} [∀ m, MeasurableSpace (S m)]
    {D : ∀ m, Cut (S m)} {Z : ℝ → ℝ → ℝ}
    {F : S d → Fin (d-1) → ℝ × ℝ → ℂ} {H : Clock.Data (D d) d}

theorem exchange_local_separation (hd : 10 ^ 250 ≤ d)
    (h₀ : q₀ᴴ = q₀) (hn₀ : q₀ ≠ 0) (ht₀ : trace q₀ = 0)
    (hr : ReferenceHeights C w) (hi : 0 ≤ C (7*C 0/5)) (he : Effective D Z)
    (hz : ∀ y, y = 0 ∨ y = 7*C 0/5 →
      Tendsto (fun u => Z u y) (𝓝[>] 0) (𝓝 (C y)))
    (hp : ∀ᵐ y ∂(D d).ν, (D d).p 0 y ≠ 0)
    (hm : ∀ i, Measurable (fun z : S d × (ℝ × ℝ) => F z.1 i z.2))
    (hu : ∀ y i z, ‖F y i z‖ = 1)
    (hW : W ≤ atTop) (h : LocalRows J W (D d) F)
    (ha : WeakStrip (D d) F
      (fun e y => |coordinate (stripWeight smoothCutoff d 0) F e y-(D d).p 0 y|))
    (hb : WeakStrip (D d) F
      (fun e y => |coordinate (stripWeight smoothCutoff d 1) F e y-H.r e 0 y|)) :
    ∀ q : Matrix (Fin d) (Fin d) ℂ, qᴴ = q → q ≠ 0 → trace q = 0 →
      Distinct q w ∧ Excludes q w ∧
      ∀ᶠ N : ℝ in atTop, ∀ n : ℕ, 128*N^3 ≤ n → BandGap (finiteRescaled q n N) w := by
  have hdim : Large d := Threshold.of_nat hd
  have hm' := he.measurable d hdim
  have hs := he.scale d hdim
  have hc := he.cost d hdim
  exact exchange_static_separation hd h₀ hn₀ ht₀ hr hi he hz hp hm hu
    (h.isometry hW h₀ ht₀ hn₀ hm' hs hc hp hm hu)
    (by positivity : (0:ℝ) ≤ d/2)
    (h.gram hW h₀ ht₀ hn₀ hm' hs hc hm hu) ha hb

end Kpz.Headline
