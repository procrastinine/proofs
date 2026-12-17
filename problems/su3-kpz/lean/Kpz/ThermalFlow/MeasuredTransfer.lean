import Kpz.ThermalFlow.HierarchyUpper
import Kpz.ThermalFlow.Temperature
import Kpz.ThermalTransport.TransferLimit

/-!
# Spin transferred through a physical cut

The charge on the left is the sum of all its microscopic spins. Its
change is measured on finite open chains with the end terms prescribed
by the cell Hamiltonian. The thermodynamic limit precedes the limit of
large times. Grouping sites changes neither time nor the charge that
passes the cut.
-/

noncomputable section

open Matrix Finset Filter Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.Setting Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalHierarchy
open Kpz.ThermalCurrent
open scoped Topology

namespace Kpz.Yangian.RationalSquare

open Cells Periodic

variable {N d m : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    {Q : RationalSquare V} {c : Flows} (hc : width c + 1 ≤ m) (v : Fin N → ℝ)
    (β : ℝ) (hv : V.act v ≠ 0)


include hv in
lemma cell_positive_spin :
    0 < (Q.cellLimit hc β).susceptibility (cellSpin (V.act v) m) := by
  rw [cellSpin_sum]
  exact (Q.cellLimit hc β).sum_positive _ (Q.cell_positive hc v β hv)

def totalCharge (Q : RationalSquare V) {c : Flows} (hc : width c + 1 ≤ m)
    (v : Fin N → ℝ) (β : ℝ) (hv : V.act v ≠ 0) : Charge (Q.cellLimit hc β).equilibrium :=
  (Q.cellLimit hc β).charge (cellSpin (V.act v) m) (Q.cell_conservation hc v)
    (cell_positive_spin hc v β hv)

theorem cell_transfer_tendsto (t : ℝ) :
    Tendsto (finiteTransfer (Q.cellEnergy hc) β (cellSpin (V.act v) m) t) atTop
      (𝓝 (‖(Q.totalCharge hc v β hv).dynamics.transfer t‖^2)) :=
  (Q.cellLimit hc β).finiteTransfer_limit _ (Q.cell_conservation hc v)
    (cell_positive_spin hc v β hv) (Q.cell_current_eq hc v) t

variable (hu : Q.HierarchyUpper) (hr : Q.HierarchyResponses)
include hu hr hv

theorem HierarchyUpper.totalLaws (hn : β ∉ Q.thermalZeros c) :
    Laws (Q.totalCharge hc v β hv).spectrum.symm (Q.totalCharge hc v β hv).correlation := by
  apply Charge.laws
  have hl : overlap (Q.moment v) G.Cadj c β ≠ 0 := mt (Q.mem_thermalZeros v β hv).mpr hn
  exact (((hr hc v hv β).responses (Q.cell_conservation hc v)
    (cell_positive_spin hc v β hv)).overlap (Complex.ofReal_ne_zero.mpr hl)).arcs
      (Q.totalCharge hc v β hv).weak (hu hc v hv β _ _)

theorem HierarchyUpper.measured_transfer (hn : β ∉ Q.thermalZeros c) :
    Tendsto (fun t => Real.log (limUnder atTop
      (finiteTransfer (Q.cellEnergy hc) β (cellSpin (V.act v) m) t)) / Real.log t)
      atTop (𝓝 (2/3)) := by
  simp_rw [fun t => (cell_transfer_tendsto (Q := Q) hc v β hv t).limUnder_eq]
  exact (hu.totalLaws hc v β hv hr hn).transfer _

end Kpz.Yangian.RationalSquare
