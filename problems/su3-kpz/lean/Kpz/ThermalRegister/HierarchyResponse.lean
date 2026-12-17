import Kpz.ThermalRegister.CutTime
import Kpz.ThermalCells.Spreading
import Kpz.YangianBoundary.MicroscopicOverlap

/-!
# From the current response of a cell to correlations of individual sites

The same overlap can be measured using the microscopic current paired
with an expanding interval of ordered pairs. When its limit is nonzero,
the second moment has a positive normalized upper limit. An upper packet
estimate then gives the full set of transport laws.
-/

noncomputable section

open Matrix Filter Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.Setting Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalHierarchy
open Kpz.ThermalCurrent
open scoped Topology

namespace Kpz.Yangian.RationalSquare

open Cells Periodic

variable {N d m : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {c : Flows} (hc : width c + 1 ≤ m) (v : Fin N → ℝ)
    (β : ℝ) (hv : V.act v ≠ 0)

/-- Physical cut responses for the total spin of a cell, with the
coefficient obtained from the static moment at the boundary. -/
def HierarchyResponses (Q : RationalSquare V) : Prop :=
  ∀ {c : Flows} {m : ℕ} [NeZero m] (hc : width c + 1 ≤ m) (v : Fin N → ℝ),
    V.act v ≠ 0 → ∀ β, (Q.cellLimit hc β).PhysicalResponses (cellSpin (V.act v) m)
      (overlap (Q.moment v) G.Cadj c β:ℂ)

variable {Q}
variable (h : Q.HierarchyResponses)
include h hv

theorem HierarchyResponses.recurrent
    (hn : ¬ Tendsto (Q.windowOverlap hc v β) atTop (𝓝 0)) :
    RecurrentMass (Q.physicalCharge hc v β hv).spectrum.currentMass :=
  (Q.cellLimit hc β).component_recurrent (Q.cell_eq hc)
    (fun i : Fin m => inside i (V.act v)) (Q.cell_conserves v (Nat.le_of_succ_le hc))
    (Q.cell_positive hc v β hv) (by rw [← cellSpin_sum]; exact h hc v hv β)
    (Complex.ofReal_ne_zero.mpr (mt (Q.microscopic_zero hc v β).mpr hn))

theorem HierarchyResponses.laws
    (hn : ¬ Tendsto (Q.windowOverlap hc v β) atTop (𝓝 0))
    (hu : (Q.cellLimit hc β).PhysicalPackets (cellSpin (V.act v) m)) :
    Laws (Q.physicalCharge hc v β hv).spectrum.symm
      (Q.physicalCharge hc v β hv).correlation := by
  apply Charge.laws
  exact (Q.cellLimit hc β).component_arcs (Q.cell_eq hc)
    (fun i : Fin m => inside i (V.act v)) (Q.cell_conserves v (Nat.le_of_succ_le hc))
    (Q.cell_positive hc v β hv) (by rw [← cellSpin_sum]; exact hu)
    (by rw [← cellSpin_sum]; exact h hc v hv β)
    (Complex.ofReal_ne_zero.mpr (mt (Q.microscopic_zero hc v β).mpr hn))

/-- All microscopic spins are observed at their original lattice
coordinates, with the thermodynamic limit preceding the time estimate. -/
theorem HierarchyResponses.site_spreading
    (hn : ¬ Tendsto (Q.windowOverlap hc v β) atTop (𝓝 0)) :
    ∃ Y : Correlation,
      (∀ (n : ℕ), width c < n → ∀ t x,
        Tendsto (fun L : ℕ => (Q.siteRing c (V.act v) (V.act v) β t x (n*L)).re)
          atTop (𝓝 (Y.C t x))) ∧
      Y.χ = Q.susceptibility v (β • c) ∧ RecurrentSpreading Y ∧
      ((Q.cellLimit hc β).PhysicalPackets (cellSpin (V.act v) m) →
        Laws (Q.physicalCharge hc v β hv).spectrum.symm Y) := by
  refine ⟨_,?_,Q.physical_susceptibility hc v β hv,
    Charge.recurrent_spreading _ (h.recurrent hc v β hv hn),h.laws hc v β hv hn⟩
  intro n hn' t x
  let _ : NeZero n := ⟨by omega⟩
  rw [Q.cell_independent hc v β hv (show width c + 1 ≤ n from hn')]
  exact Q.spin_limit hn' v β hv t x

end Kpz.Yangian.RationalSquare
