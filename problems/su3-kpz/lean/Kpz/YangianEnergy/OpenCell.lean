import Kpz.YangianEnergy.OpenDensity
import Kpz.YangianEnergy.CellInterval
import Kpz.YangianBoundary.FarComparison
import Kpz.YangianEnergy.Moment

/-!
# Exact removal of the end cell

For an interaction of range at most m, delete the increments attached to
the first m letters of the open row, including its reserved site. The
remaining Hamiltonian is precisely the open chain of complete cells.
-/

noncomputable section

open Fin.NatCast
open Matrix Finset Filter Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.Setting Kpz.Singlet Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalHierarchy
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexConjugate Kronecker

namespace Kpz.Yangian.BoundaryRow

open Periodic Cells

variable {N d L : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V)

variable [NeZero d] {m n : ℕ} [NeZero m] {x : Flows}

omit [NeZero m] in
lemma rev_index_test (p : Fin (n+1)) (a : Fin m) :
    m ≤ (index m (n+1) (p,a)).rev.val ↔ p ≠ Fin.last n := by
  rw [Fin.val_rev,index_val,Nat.mul_succ]
  by_cases h : p = Fin.last n
  · subst p
    simp only [Fin.val_last,ne_eq,not_true_eq_false,iff_false]
    omega
  have hp : p.val + 1 ≤ n := by
    have : p.val ≠ n := fun he => h (Fin.ext he)
    omega
  have hh := Nat.mul_le_mul_left m hp
  rw [Nat.mul_succ] at hh
  exact iff_of_true (by omega) h

def retained (v : Fin N → ℝ) (x : Flows) (m L : ℕ) [NeZero L] : Obs d L :=
  ∑ i, FiniteRange.retain (openTerms Q v 0 x) (fun i => m ≤ i.val) i

omit [NeZero m] in
lemma retained_sum (v : Fin N → ℝ) (hx : width x ≤ m) [NeZero L] :
    permutation Fin.revPerm (retained Q v x m L) =
      ∑ i : Fin L, if m ≤ i.rev.val then Q.flowDensity i x else 0 := by
  rw [retained,map_sum,← Equiv.sum_comp (Fin.revPerm (n := L))
    (fun i => permutation Fin.revPerm
      (FiniteRange.retain (openTerms Q v 0 x) (fun i => m ≤ i.val) i))]
  refine sum_congr rfl fun i _ => ?_
  simp only [FiniteRange.retain,Fin.revPerm_apply]
  split
  · rename_i hi
    rw [reflected_density Q v x _ (hx.trans hi),Fin.rev_rev]
  · exact map_zero _

theorem retained_grouped (v : Fin N → ℝ) (hx : width x ≤ m) (hL : 4 ≤ n+1) :
    cellMap d m (n+1) (permutation Fin.revPerm (retained Q v x m (m*(n+1)))) =
      bondEnergy (openBond (Q.localTerm hx).bond_herm) (univ : Finset (Fin n)) := by
  rw [retained_sum Q v hx,← Equiv.sum_comp (index m (n+1))
    (fun i => if m ≤ i.rev.val then Q.flowDensity i x else 0),Fintype.sum_prod_type,
    map_sum,← Periodic.open_sum hL]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p = Fin.last n
  · simp only [rev_index_test,unwrapped,hp,ne_eq,not_true_eq_false,ite_false,
      ite_true,sum_const_zero,map_zero]
  simp only [rev_index_test,ite_eq_left hp,unwrapped,ite_eq_right hp]
  exact (Q.localTerm hx).cell_sum hL p

end Kpz.Yangian.BoundaryRow
