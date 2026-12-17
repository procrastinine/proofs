import Kpz.YangianBoundary.CellMeans
import Kpz.YangianBoundary.WardState

/-!
# The ordered spin overlap after grouping sites

The contraction across a cut needs rotations at the microscopic sites.
For an invariant cell Hamiltonian we can pull the Gibbs functional back
to those sites, with the same total Lie charge on either side of the
identification.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Cells

open Periodic

variable {N d m L : ℕ} {G : LieAlg N} (V : Rep G (Fin d)) (q : One d)


open BoundaryRow

lemma rotation_grouped (H : Obs (d^m) L) (β : ℝ)
    (h : Commute H (charge (cellSpin q m))) :
    rotationZero ((insertedMean H 1 β).comp (cellMap d m L).toLinearMap) q := by
  intro A
  change insertedMean H 1 β (cellMap d m L (adM (charge q) A)) = _
  have ht : cellMap d m L (charge q) = charge (cellSpin q m) := charge_grouped q
  rw [ad_apply,map_sub,map_mul,map_mul,ht,← ad_apply]
  exact insertedMean_rotation _ _ _ _ h (Commute.one_left _) _

lemma left_grouped (i : Fin L) (j : Fin (m*L)) (hj : j.val = m*i.val) :
    cellMap d m L (left j q) = left i (cellSpin q m) := by
  rw [left_segment,left_segment,hj]
  simpa only [Nat.mul_zero] using segmentSpin_grouped (m:=m) (L:=L) q 0 i.val

theorem grouped_crossing [NeZero d] [NeZero m] (v : Fin N → ℝ)
    (H : Obs (d^m) L) (β : ℝ) (i : Fin L)
    (ha : ∀ a, Commute H (charge (cellSpin (V.T a) m)))
    (hv : Commute H (charge (cellSpin (V.act v) m))) :
    gibbs H β (spinDeriv (left i (cellSpin (V.act v) m))
      (cellMap d m L (ordered V (V.act v) (m*L)))) =
      -(G.Cadj:ℂ) * gibbs H β (crossing (cellSpin (V.act v) m) 0 i.val L) := by
  let j : Fin (m*L) := ⟨m*i.val,Nat.mul_lt_mul_of_pos_left i.isLt (NeZero.pos _)⟩
  have e := crossing_functional ((insertedMean H 1 β).comp (cellMap d m L).toLinearMap) j v
    (fun a => rotation_grouped _ _ _ (ha a)) (rotation_grouped _ _ _ hv)
  have hr : cellMap d m L (right j (V.act v)) = segmentSpin (cellSpin (V.act v) m) i.val L := by
    rw [right_segment]
    exact segmentSpin_grouped _ _ _
  simp only [LinearMap.comp_apply,AlgEquiv.toLinearMap_apply,insertedMean,LinearMap.coe_mk,
    AddHom.coe_mk,one_mul,spinDeriv,map_smul,map_sub,map_mul,left_grouped _ i j rfl,hr] at e
  simpa only [spinDeriv,crossing,left_segment,gibbs_smul,gibbs_sub,smul_eq_mul] using e

end Kpz.Yangian.Cells

namespace Kpz.Yangian.RationalSquare

open Kpz.Setting Cells Periodic

variable {N d m n : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {c : Flows} (hc : width c + 1 ≤ m) (v : Fin N → ℝ) (β : ℝ)

def cellOrder (m n : ℕ) :=
  cellMap d m (edges n+1) (ordered V (V.act v) (m*(edges n+1)))

theorem cell_crossing (n : ℕ) :
    gibbs (chainH (Q.cellEnergy hc) n) β
      (spinDeriv (chainQ (cellSpin (V.act v) m) n) (cellOrder (V:=V) v m n)) =
    -(G.Cadj:ℂ) * gibbs (chainH (Q.cellEnergy hc) n) β
      (crossing (cellSpin (V.act v) m) 0 (n+2) (edges n+1)) :=
  grouped_crossing V v _ β (cut n)
    (fun a => (Q.cellEnergy hc).HZ_comm_total (Q.cell_basis hc a) 0 _)
    ((Q.cellEnergy hc).HZ_comm_total (Q.cell_conservation hc v) 0 _)

def orderedProduct (n : ℕ) :=
  chainJ (Q.cellEnergy hc) (cellSpin (V.act v) m) n * cellOrder (V:=V) v m n

def openOrdered (n : ℕ) := gibbs (chainH (Q.cellEnergy hc) n) β (Q.orderedProduct hc v n)

theorem ordered_same_limit :
    Tendsto (fun n => Q.openOrdered hc v β n -
      bulkValue (Q.cellEnergy hc) β (Q.orderedProduct hc v n)) atTop (𝓝 0) := by
  simpa only [openOrdered,orderedProduct,cellOrder,ordered_array] using
    orderedArray_same_limit (pairFirst V (V.act v) m) (pairLast V m) pairIndices
      (Q.cell_zero_current hc v β) (Q.cell_zero_pairFirst hc v β) (Q.cell_zero_pairLast hc β)

end Kpz.Yangian.RationalSquare
