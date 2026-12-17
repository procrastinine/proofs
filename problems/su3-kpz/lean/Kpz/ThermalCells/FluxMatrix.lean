import Kpz.ThermalCells.Dipole

/-!
# Two equivalent ways to count a microscopic current

We group the current of a finite-range interaction by the cell
in which each local term begins. The resulting two-cell observable
is exactly the one obtained from the microscopic continuity equations.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast
open Kpz.ThermalState Kpz.ThermalHierarchy Kpz.ThermalTransport
open scoped Kronecker

namespace Kpz.Yangian
open Cells Periodic

variable {d m L : ℕ} [NeZero d] [NeZero m] [NeZero L] {q : One d}

namespace Cells

omit [NeZero L] [NeZero d] [NeZero m] in
lemma twoMap_charge (q : One d) :
    twoMap d m (charge q) = total (∑ a : Fin m, inside a q) := by
  rw [charge,← Equiv.sum_comp (index m 2),Fintype.sum_prod_type,Fin.sum_univ_two]
  simp only [map_add,map_sum,twoMap_left,twoMap_right]
  rw [← Finset.sum_add_distrib]
  rfl

omit [NeZero L] [NeZero d] [NeZero m] in
lemma twoMap_dipole (q : One d) :
    twoMap d m (dipole m q) =
      ∑ a : Fin m, (a.val • ((1 : One (d^m)) ⊗ₖ inside a q) -
        (m-a.val) • (inside a q ⊗ₖ (1 : One (d^m)))) := by
  rw [dipole,← Equiv.sum_comp (index m 2),Fintype.sum_prod_type,Fin.sum_univ_two,
    map_add,map_sum,map_sum,← Finset.sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  simp only [index_val,Fin.val_zero,Fin.val_one,mul_zero,mul_one,add_zero,map_smul,
    twoMap_left,twoMap_right,Nat.cast_add,add_sub_cancel_right]
  rw [← Nat.cast_smul_eq_nsmul ℂ (m-a.val),Nat.cast_sub a.isLt.le,← neg_sub (m:ℂ),
    neg_smul,neg_add_eq_sub,Nat.cast_smul_eq_nsmul ℂ a.val]

omit [NeZero L] [NeZero d] [NeZero m] in
theorem flux_dipole (h : Two (d^m)) (q : One d) :
    cellFlux h (fun a : Fin m => inside a q) =
      Complex.I • adM h (twoMap d m (dipole m q)) := by
  rw [twoMap_dipole,cellFlux,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [incoming,ThermalTransport.outgoing,map_sub,map_nsmul,map_nsmul,smul_sub,
    smul_comm Complex.I a.val,smul_comm Complex.I (m-a.val),neg_smul,smul_neg,sub_eq_add_neg]

end Cells

namespace RationalSquare

variable {N : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} (Q : RationalSquare V)
    {c : Flows} (hc : width c + 1 ≤ m) (v : Fin N → ℝ)

theorem cell_conserves (hw : width c ≤ m) :
    Commute (Q.localTerm hw).bond (total (∑ a : Fin m, inside a (V.act v))) := by
  rw [← twoMap_charge,LocalTerm.bond]
  apply Commute.map
  exact Commute.sum_left _ _ _ fun a _ => Q.flowDensity_direction c _ v

theorem cell_current :
    cellFlux (Q.localTerm (Nat.le_of_succ_le hc)).bond (fun a : Fin m => inside a (V.act v)) =
      (Q.currentTerm hc v).bond := by
  rw [flux_dipole,LocalTerm.bond,LocalTerm.bond,ad_apply,
    ← map_mul,← map_mul,← map_sub,← map_smul,Finset.sum_mul,Finset.mul_sum,
    ← Finset.sum_sub_distrib,Finset.smul_sum]
  refine congrArg (twoMap d m) (Finset.sum_congr rfl fun a _ => ?_)
  let i := index m 2 (0,a)
  have hh : i.val + m ≤ m*2 := by
    simp only [i,index_val,Fin.val_zero,mul_zero,add_zero]
    omega
  exact (anchored_dipole ((Q.flow_local c i).widen (Nat.le_of_succ_le hc))
    (Q.flowDensity_direction c i v) hh m).symm

end RationalSquare
end Kpz.Yangian
