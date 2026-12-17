import Kpz.ThermalFlow.SpinUpper

/-!
# Scattering estimates on a blocked thermal chain

Both scattering estimates use only the total spin of a cell. The
result is stated for the physical charge with the full set of slots.
The upper bound does not require a nonzero overlap.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalState Kpz.Yangian Kpz.ThermalCurrent
open scoped InnerProductSpace Kronecker

namespace Kpz.ThermalTransport.GibbsLimit

variable {d m : ℕ} [NeZero d] [NeZero m] {η : Bond d} {h : Two d} {β : ℝ}
    (G : GibbsLimit η β) (he : η.h = toCfg h) (q : Fin m → One d)
    (hi : Commute h (total (∑ i, q i)))
    (hp : 0 < (G.equilibrium.phi (G.probe ((∑ i, q i) ⊗ₖ 1))
      (G.probe ((∑ i, q i) ⊗ₖ 1)) 0 0).re)

theorem component_upper (hu : G.PhysicalPackets (∑ i, q i)) :
    UpperArc (G.componentCharge he q hi hp).spectrum.currentMass :=
  G.component_upper_of_spin he q hi hp hu.spinUpper

theorem component_arcs {L : ℂ} (hu : G.PhysicalPackets (∑ i, q i))
    (hr : G.PhysicalResponses (∑ i, q i) L) (hl : L ≠ 0) :
    Arcs (G.componentCharge he q hi hp).spectrum.currentMass :=
  G.component_arcs_of_spin he q hi hp hu.spinUpper hr hl

end Kpz.ThermalTransport.GibbsLimit
