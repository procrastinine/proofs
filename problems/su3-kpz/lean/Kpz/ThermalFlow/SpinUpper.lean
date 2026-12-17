import Kpz.ThermalCells.ArcTransfer
import Kpz.ThermalCells.CellCharge
import Kpz.ThermalCurrent.Bond

/-!
# Two ways to bound the current of a cell

For a transfer from cells to individual spins only the bound on the
current mass is needed. A packet estimate is one way to supply that
bound. The lower response can be obtained independently, using a
different family of probes.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalState Kpz.Yangian Kpz.ThermalCurrent
open scoped InnerProductSpace Kronecker

namespace Kpz.ThermalTransport.GibbsLimit

variable {d m : ℕ} [NeZero d] [NeZero m] {η : Bond d} {h : Two d} {β : ℝ}

def SpinUpper (G : GibbsLimit η β) (q : One d) : Prop :=
  ∀ (hc : η.Conserves q) (hp : 0 < G.susceptibility q),
    UpperArc (G.charge q hc hp).spectrum.currentMass

theorem PhysicalPackets.spinUpper {G : GibbsLimit η β} {q : One d} (h : G.PhysicalPackets q) :
    G.SpinUpper q :=
  fun hc hp => (h.packets hc hp).rows.averaging.upper (G.charge q hc hp).weak

variable (G : GibbsLimit η β) (he : η.h = toCfg h) (q : Fin m → One d)
    (hi : Commute h (total (∑ i, q i)))
    (hp : 0 < (G.equilibrium.phi (G.probe ((∑ i, q i) ⊗ₖ 1))
      (G.probe ((∑ i, q i) ⊗ₖ 1)) 0 0).re)

include he hi in
omit [NeZero m] in
lemma sum_conservation : η.Conserves (∑ i, q i) := by
  let p := ∑ i, q i
  have H : h * (p ⊗ₖ 1 + 1 ⊗ₖ p) = (p ⊗ₖ 1 + 1 ⊗ₖ p) * h := hi.eq
  have hc := congrArg toCfg H
  rw [toCfg_mul,toCfg_mul,toCfg_add,toCfg_kron_one,toCfg_one_kron,← he] at hc
  exact hc

include hp in
omit [NeZero m] in
lemma sum_positive : 0 < G.susceptibility (∑ i, q i) := by
  rw [G.probe_left,← G.equilibrium.static_sum (G.embed_local _)] at hp
  change 0 < ∑' x, (⟪G.form.embed (spinDensity (∑ i, q i)),
    G.form.T x (G.form.embed (spinDensity (∑ i, q i)))⟫_ℂ).re at hp
  simpa only [G.form.T_embed,G.inner_embed,susceptibility] using hp

theorem component_upper_of_spin (hu : G.SpinUpper (∑ i, q i)) :
    UpperArc (G.componentCharge he q hi hp).spectrum.currentMass := by
  let hc := sum_conservation he q hi
  let hq := G.sum_positive q hp
  let A := G.charge (∑ i, q i) hc hq
  have ha : A.q = ∑ i, (G.components he q hi).q i := by
    rw [G.sum_components,G.probe_left]; rfl
  exact (G.components he q hi).upper_transfer A ha (by rw [G.sum_components]; exact hp)
    (hu hc hq)

theorem component_arcs_of_spin {L : ℂ} (hu : G.SpinUpper (∑ i, q i))
    (hr : G.PhysicalResponses (∑ i, q i) L) (hl : L ≠ 0) :
    Arcs (G.componentCharge he q hi hp).spectrum.currentMass := by
  let hc := sum_conservation he q hi
  let hq := G.sum_positive q hp
  let A := G.charge (∑ i, q i) hc hq
  have ha : A.q = ∑ i, (G.components he q hi).q i := by
    rw [G.sum_components,G.probe_left]; rfl
  exact (G.components he q hi).transfer_arcs A ha (by rw [G.sum_components]; exact hp)
    (((hr.responses hc hq).overlap hl).arcs A.weak (hu hc hq))

end Kpz.ThermalTransport.GibbsLimit
