import Kpz.Headline.TraceFirstStep
import Kpz.Headline.TraceRectangle
import Kpz.Headline.TracePhysicalHeight
import Kpz.Profile.WaveUniformGridLimit

/-!
# Separation of the spin transform from every width of the reference profile

The time estimates and the disk calculation apply to the same
physical cut at every sufficiently large dimension.

-/

noncomputable section

open Real Matrix Filter MeasureTheory
open scoped Topology

namespace Kpz.Headline

open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate
open Kpz.Profile.UniformColour.Certificate.Reference Kpz.Profile.Schur.ComplexKernel

variable {B : Static.Family} {d : ℕ} {w : ℝ → ℝ}

theorem Static.Family.Timed.intermediate (h : B.Timed) (d : ℕ) (hd : Large d) :
    Segment.IntermediateLaw (B.D d) d := by
  have hn := Static.Family.dimension hd
  let : NeZero d := ⟨by omega⟩
  let : NeZero (d-1) := ⟨by omega⟩
  have m := B.model d hn
  obtain ⟨_,hh,ht⟩ := Kpz.Profile.Cut.normalize_probe m.hermitian m.traceless
  exact m.source.classical.intermediateLaw hn m.source.regular hh ht m.moment m.measurable
    m.scale m.cost (h.finite d hn) m.source.origin m.stationary hd

theorem Static.Family.Timed.effective (h : B.Timed) :
    Effective B.D measurement :=
  B.of_first_step (fun m hm => h.finite m (Static.Family.dimension hm)) h.first_step h.intermediate B.squares

theorem exchange_timed_separation (hd : 10^250 ≤ d)
    (hW : Shape w) (hw : ∀ y, 0 ≤ w y) (hk : KpzLaw w) :
    ∀ q : Matrix (Fin d) (Fin d) ℂ, qᴴ = q → q ≠ 0 → trace q = 0 →
      Distinct q w ∧ Excludes q w ∧
      ∀ᶠ N : ℝ in atTop, ∀ n : ℕ, 128*N^3 ≤ n → BandGap (finiteRescaled q n N) w := by
  have hd' := Static.Family.dimension (Threshold.of_nat hd)
  let : NeZero d := ⟨by omega⟩
  let : NeZero (d-1) := ⟨by omega⟩
  obtain ⟨B,h⟩ := Static.Family.timed
  exact h.separation hd hW hw hk h.effective

end Kpz.Headline
