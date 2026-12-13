import Kpz.Headline.TraceFamily
import Kpz.Headline.TraceStatic

/-!
# Physical tests for the exchange chain

We use a family of spectral measures constructed from the real rectangular
rows. The normalization, scaling, angular inequalities and every
finite-list identity then follow before specifying the limiting frequency.
-/

noncomputable section

open Real Matrix Filter MeasureTheory
open scoped Topology

namespace Kpz.Headline

open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate
open Kpz.Profile.UniformColour.Certificate.Reference
open Kpz.Profile.UniformColour.Certificate.Clock.Data
open Kpz.Profile.Scatter.Cell Static

variable {d : ℕ} [NeZero d] [NeZero (d-1)] {C w : ℝ → ℝ} {Z : ℝ → ℝ → ℝ}

theorem exchange_measured_separation (B : Static.Family) (hd : 10 ^ 250 ≤ d)
    (hr : ReferenceHeights C w) (hi : 0 ≤ C (7*C 0/5))
    (ht : ∀ m : ℕ, Large m → Nonempty (Clock.Data (B.D m) m))
    (hs : ∀ m : ℕ, Large m → Segment.IntermediateLaw (B.D m) m)
    (hq : Square B.D Z)
    (hz : ∀ y, y = 0 ∨ y = 7*C 0/5 →
      Tendsto (fun u => Z u y) (𝓝[>] 0) (𝓝 (C y)))
    {F : PhysicalSpace d → Fin (d-1) → ℝ × ℝ → ℂ}
    {H : Clock.Data (B.D d) d}
    (hf : Version (B.D d) (observed d) F)
    (ha : WeakStrip (B.D d) F
      (fun e y => |coordinate (stripWeight smoothCutoff d 0) F e y-(B.D d).p 0 y|))
    (hb : WeakStrip (B.D d) F
      (fun e y => |coordinate (stripWeight smoothCutoff d 1) F e y-H.r e 0 y|)) :
    ∀ q : Matrix (Fin d) (Fin d) ℂ, qᴴ = q → q ≠ 0 → trace q = 0 →
      Distinct q w ∧ Excludes q w ∧
      ∀ᶠ N : ℝ in atTop, ∀ n : ℕ, 128*N^3 ≤ n → BandGap (finiteRescaled q n N) w := by
  have hm := B.model d (Static.Family.dimension (Threshold.of_nat hd))
  exact exchange_static_separation (H := H) hd hm.hermitian hm.nonzero hm.traceless hr hi
    (B.effective ht hs hq) hz hm.source.nonzero hf.measurable hf.unit
    (hf.isometry hm.isometry) (by positivity : 0 ≤ (d:ℝ)/2) (hf.gram hm.gram) ha hb

end Kpz.Headline
