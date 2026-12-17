import Kpz.ModeExclusion.GaugeCarrierLimit
import Kpz.ModeExclusion.GaugeShortArc
import Kpz.ModeExclusion.FejerDecay
import Kpz.Profile.ScatterGaugeCriterion
import Kpz.Profile.SharpPhysical

/-!
# Decay of the exchange-chain response at every fixed colour number
-/

noncomputable section
open Matrix Filter Topology Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Fibre Kpz.Setting
open Kpz.LaxFamily MeasureTheory

namespace Kpz.Profile

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ} {G : ℝ → ℝ}

theorem StrongLimit.short_arc (hg : StrongLimit q G) (hd : 2 ≤ d)
    (hh : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0) : Gauge.ShortArc G := by
  obtain ⟨S,hS,hP,_⟩ := permLaxFamilyExists d hd
  obtain ⟨κ,hκ,J,hJ⟩ := Gauge.simultaneous_physical hS hP
  exact Gauge.Shear.short_arc J hJ hP
    (fun i => Gauge.Shear.basis_carrier_limit hg hd hh h₀ ht i (J i))

theorem StrongLimit.response_vanishes (hg : StrongLimit q G) (hd : 2 ≤ d)
    (hh : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0) :
    Tendsto (response G) atTop (𝓝 0) :=
  (hg.short_arc hd hh h₀ ht).vanishes hg hd hh h₀ ht

end Kpz.Profile
