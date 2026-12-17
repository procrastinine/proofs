import Kpz.ThermalFlow.CellTail
import Kpz.ThermalFlow.GradedInterior
import Kpz.ThermalFlow.CellBuffer
import Kpz.ThermalVertex.AutomaticSpin
import Kpz.ThermalCells.Physical

/-!
# Packet construction for graded probes

All estimates except the free-interval current cancellation follow by
grouping. In particular, no irreducibility or multiplicity assumption on
the tensor product of spins inside a cell is needed.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalCurrent Kpz.ThermalRegister
open Kpz.ThermalHierarchy Kpz.ThermalVertex Kpz.Yangian.Cells Kpz.Yangian.Cells.Displacement
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

namespace Kpz.ThermalFlow

variable {N d m : ℕ} [NeZero d] [NeZero m] {S : Kpz.LaxFamily.Setting N d}
    {ι : ℕ → Type} [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)] [∀ s, Nonempty (ι s)]
    {A : ∀ s, Rep S.𝔤 (ι s)} {X : ∀ s, 1 ≤ s → AbsorbingGraph S (A s)}
    {c : Flows} {β : ℝ} {v : Fin N → ℝ}

theorem cell_positive (Q : RationalSquare S.V) (hc : Periodic.width c + 1 ≤ m)
    (hv : S.V.act v ≠ 0) (β : ℝ) :
    0 < (Q.cellLimit hc β).susceptibility (cellSpin (S.V.act v) m) := by
  rw [cellSpin_sum]
  exact (Q.cellLimit hc β).sum_positive _ (Q.cell_positive hc v β hv)

theorem graded_packets_of_exterior (h : GradedHyp X) (Q : RationalSquare S.V)
    (hc : Periodic.width c + 1 ≤ m) (hv : S.V.act v ≠ 0) (β : ℝ)
    (ho : ∃ D : ℝ, ∃ e : ℕ, 0 ≤ D ∧ ∀ᶠ s : ℕ in atTop, ∀ hs,
      Exterior (Q.cellEnergy hc) β (cellSpin (S.V.act v) m)
        (cellGate ((X s hs).gate 0) m) s D e) :
    (Q.cellLimit hc β).PhysicalPackets (cellSpin (S.V.act v) m) := by
  obtain ⟨lo,hi,hlo,hA⟩ := h.growth
  have hV := Q.singleSpin
  let η := Periodic.openBond S.h_herm
  obtain ⟨C,θ,hC,hθ,ht,hI⟩ := cell_inside h hV (Q.conserves_cell hc) v β
  exact packets_of_tail (A₀:=A) (R₀:=fun s hs => (X s hs).gate 0)
    (Q.cellLimit hc β) (Q.conserves_cell hc) (Q.conserves_direction hc v)
    (cell_positive Q hc hv β) (fun _ hs => (X _ hs).rotates 0)
    (graded_loss X (η:=η) rfl hv hV hlo hA) (cell_slide h Q hc)
    (fun s t hs ht => h.channels s t hs ht (fun _ => 0))
    (cell_buffer h (Q.conserves_cell hc) β) ⟨C,θ,4,hC,hθ,ht,hI⟩ ho

end Kpz.ThermalFlow
