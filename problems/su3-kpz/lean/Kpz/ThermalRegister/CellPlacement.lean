import Kpz.ThermalCells.CellRows
import Kpz.ThermalRegister.CellTrace
import Kpz.ThermalTransport.ProductBlocks

/-!
# Placing a local observable in a chain of cells

An interval padded by identities in microscopic coordinates is exactly
the same observable as the one padded in cell coordinates. Both maps
are algebra homomorphisms, so it suffices to compare single sites.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open Kpz.ThermalVertex Kpz.ThermalCurrent.Sparse Kpz.ThermalTransport.Difference
open Kpz.ThermalState.Block
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.Yangian.Cells

variable {d m r o L x l N : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {α : Type} [Fintype α] [DecidableEq α]

lemma cellMap_star (A : Obs d (m*L)) :
    cellMap d m L Aᴴ = (cellMap d m L A)ᴴ :=
  (conjTranspose_reindex ..).symm

lemma cellMap_spin (X : One d) :
    cellMap d m L (sumSpin X (m*L)) = sumSpin (cellSpin X m) L :=
  charge_grouped X

lemma cellMap_inv_star (A : Obs (d^m) L) :
    (cellMap d m L).symm Aᴴ = ((cellMap d m L).symm A)ᴴ := by
  apply (cellMap d m L).injective
  rw [cellMap_star,AlgEquiv.apply_symm_apply,AlgEquiv.apply_symm_apply]

lemma cellMap_inv_trace (A : Obs (d^m) L) : ntr ((cellMap d m L).symm A) = ntr A := by
  rw [← cellMap_ntr,AlgEquiv.apply_symm_apply]

variable [NeZero d]

theorem cellMap_pad (ho : o+r ≤ L) (A : Obs d (m*r)) :
    cellMap d m L (padL d 0 (m*L) (m*o) (m*r) A) =
      padL (d^m) 0 L o r (cellMap d m r A) := by
  have hm : m*o+m*r ≤ m*L := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left m ho
  have hc (j : Fin (m*r)) (X : One d) :
      cellMap d m L (padL d 0 (m*L) (m*o) (m*r) (loc j X)) =
        padL (d^m) 0 L o r (cellMap d m r (loc j X)) := by
    obtain ⟨⟨p,a⟩,rfl⟩ := (index m r).surjective j
    let p' : Fin L := ⟨o+p.val,by omega⟩
    have hp : (index m L (p',a)).val = m*o + (index m r (p,a)).val := by
      rw [index_val,index_val,show p'.val = o+p.val by rfl,Nat.mul_add]
      omega
    rw [padL_loc hm _ _ _ hp,cellMap_loc,cellMap_loc,padL_loc ho _ p p' rfl]
  have ht (Y : Fin (m*r) → One d) (k : ℕ) (hk : k ≤ m*r) :
      cellMap d m L (padL d 0 (m*L) (m*o) (m*r) (tpv (rk k Y))) =
        padL (d^m) 0 L o r (cellMap d m r (tpv (rk k Y))) := by
    induction k with
    | zero => rw [tpv_rk_zero,padL_one,map_one,map_one,padL_one]
    | succ k ih =>
      rw [tpv_rk_succ Y hk,padL_mul hm,map_mul,map_mul,padL_mul ho,hc,ih (by omega)]
  rw [← complete A,map_sum,map_sum,map_sum,map_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [map_smul,map_smul,map_smul,map_smul]
  simpa only [rk_self,Fv] using congrArg ((cf v A) • ·)
    (ht (fun i => fL (v i)) (m*r) le_rfl)

theorem cellMap_inv_pad (ho : o+r ≤ L) (A : Obs (d^m) r) :
    (cellMap d m L).symm (padL (d^m) 0 L o r A) =
      padL d 0 (m*L) (m*o) (m*r) ((cellMap d m r).symm A) := by
  apply (cellMap d m L).injective
  rw [cellMap_pad ho,AlgEquiv.apply_symm_apply,AlgEquiv.apply_symm_apply]

end Kpz.Yangian.Cells
