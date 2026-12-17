import Kpz.YangianBoundary.CellSplit
import Kpz.ThermalCells.Physical
import Kpz.ThermalCells.Scattering

/-!
# Spin means for a finite chain of cells

The cell representation may be reducible. The adjoint Casimir still
forces each microscopic spin to have zero mean, since the spin in a
given slot is equivariant under a common rotation of all slots.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.RationalSquare

open Kpz.Setting Cells Periodic

variable {N d m n : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {c : Flows} (hc : width c + 1 ≤ m) (v : Fin N → ℝ) (β : ℝ)
theorem cell_conservation :
    (Q.cellEnergy hc).Conserves (cellSpin (V.act v) m) := by
  rw [cellSpin_sum]
  exact Kpz.ThermalTransport.GibbsLimit.sum_conservation (Q.cell_eq hc)
    (fun i => inside i (V.act v)) (Q.cell_conserves v (Nat.le_of_succ_le hc))

theorem cell_basis (a : Fin N) :
    (Q.cellEnergy hc).Conserves (cellSpin (V.T a) m) := by
  simpa only [V.act_single] using Q.cell_conservation hc (Pi.single a 1)

theorem cell_current_eq (n : ℕ) :
    ThermalState.current (chainH (Q.cellEnergy hc) n) (chainQ (cellSpin (V.act v) m) n) =
      chainJ (Q.cellEnergy hc) (cellSpin (V.act v) m) n := by
  let η := Q.cellEnergy hc
  let A := cellSpin (V.act v) m
  have hi : Commute (Q.localTerm (Nat.le_of_succ_le hc)).bond (total A) := by
    rw [show A = _ from cellSpin_sum (V.act v) m]
    exact Q.cell_conserves v _
  have hp (i : Fin (edges n)) :
      adM (η.bondF 0 (edges n+1) (i.val:ℤ)) (left (cut n) A) =
        if middle n = i then
          adM (η.bondF 0 (edges n+1) (i.val:ℤ)) (loc i.castSucc A) else 0 := by
    simpa only [left,cut,Fin.succ_inj] using
      (onBond_of_comm (Q.cell_eq hc) i hi).partialSum (cut n)
  change ThermalState.current (η.HZ 0 (edges n+1)) (left (cut n) A) = _
  rw [ThermalState.current,spinDeriv,HZ_bonds,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  simp only [← ad_apply,hp,sum_ite_eq,mem_univ,ite_true]
  rfl

theorem cell_zero_current (n : ℕ) :
    gibbs (chainH (Q.cellEnergy hc) n) β (chainJ (Q.cellEnergy hc) (cellSpin (V.act v) m) n) = 0 := by
  rw [← Q.cell_current_eq hc v n,ThermalState.current,gibbs_neg,gibbs_spinDeriv _ _ _ _ (Commute.refl _),neg_zero]

theorem cell_zero_inside (a : Fin m) :
    ZeroSpin (Q.cellEnergy hc) β (inside a (V.act v)) := by
  intro k i
  let H := (Q.cellEnergy hc).HZ 0 k
  let F := (locL i).comp (insideMap d a)
  have hz : gibbs H β (F (V.cas (V.act v))) = 0 := by
    rw [Rep.cas,map_sum,gibbs_sum]
    refine sum_eq_zero fun b _ => ?_
    change gibbs H β (loc i (inside a (adM (V.T b) (adM (V.T b) (V.act v))))) = 0
    rw [← inside_action]
    exact gibbs_loc_ad 0 i β _ _ (Q.cell_basis hc b)
  rw [V.cas_act,map_smul,gibbs_smul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (Complex.ofReal_ne_zero.mpr G.Cadj_pos.ne')

theorem cell_zero_basis (a : Fin m) (b : Fin N) :
    ZeroSpin (Q.cellEnergy hc) β (inside a (V.T b)) := by
  simpa only [V.act_single] using Q.cell_zero_inside hc (Pi.single b 1) β a

theorem cell_zero_spin :
    ZeroSpin (Q.cellEnergy hc) β (cellSpin (V.act v) m) := by
  intro k i
  rw [cellSpin_sum,loc_sum,gibbs_sum]
  exact sum_eq_zero fun a _ => Q.cell_zero_inside hc v β a k i

theorem cell_zero_pairFirst (x : PairClass N m) :
    ZeroSpin (Q.cellEnergy hc) β (pairFirst V (V.act v) m x) := by
  have h (a : Fin m) (b : Fin N) :
      ZeroSpin (Q.cellEnergy hc) β (inside a (adM (V.T b) (V.act v))) := by
    intro k i
    rw [← inside_action]
    exact gibbs_loc_ad 0 i β _ _ (Q.cell_basis hc b)
  intro k i
  rcases x with b|⟨b,t⟩
  · rw [pairFirst,cellSpin_sum,loc_sum,gibbs_sum]
    exact sum_eq_zero fun a _ => h a b k i
  · rw [pairFirst,earlier,loc_sum,gibbs_sum]
    exact sum_eq_zero fun a _ => h a b k i

theorem cell_zero_pairLast (x : PairClass N m) :
    ZeroSpin (Q.cellEnergy hc) β (pairLast V m x) := by
  rcases x with b|⟨b,t⟩
  · intro k i
    rw [pairLast,cellSpin_sum,loc_sum,gibbs_sum]
    exact sum_eq_zero fun a _ => Q.cell_zero_basis hc β a b k i
  · exact Q.cell_zero_basis hc β t b

end Kpz.Yangian.RationalSquare
