import Kpz.ThermalCells.EncodeGate
import Kpz.ThermalCurrent.VertexPartial
import Kpz.ThermalCurrent.Contraction

/-!
# Regrouping a sweep into physical cells

The identity holds also for a prefix ending at a cell boundary.
It does not use the interaction or any symmetry of the gate.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalCurrent Kpz.ThermalState Kpz.ThermalTransport.Auxiliary
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Cells

variable {α : Type} [Fintype α] [DecidableEq α] {d m L k : ℕ}

lemma place_prefix (R : Gate α d) (p : Fin L) (hk : k ≤ m) :
    R.Uk (r := m*L) (k + m*p.val) =
      inCell p (R.Uk (r := m) k) * R.Uk (m*p.val) := by
  induction k with
  | zero =>
    rw [zero_add,Gate.Uk,map_one,Matrix.one_mul]
  | succ k ih =>
    let a : Fin m := ⟨k,hk⟩
    have hp : k + m*p.val < m*L := by
      simpa only [index_val,a] using (index m L (p,a)).isLt
    rw [Nat.succ_add,R.Uk_succ hp,ih (by omega),R.Uk_succ hk,map_mul,Matrix.mul_assoc]
    congr 1
    have he := extend_at _ _ _ (placeCell_loc (d := d) p a) R.R
    have hj : index m L (p,a) = ⟨k+m*p.val,hp⟩ := Fin.ext (index_val p a)
    rw [hj] at he
    exact he.symm

lemma cellMap_inCell (p : Fin L) (X : PairM α (Cfg d m)) :
    extend α (cellMap d m L).toAlgHom (inCell p X) =
      thA p (encodeRegister α d m X) := by
  rw [kron_decomp X]
  simp only [inCell,encodeRegister,map_sum,map_smul,map_mul,extend_aux,extend_site,
    thA_aux,thA_site,AlgEquiv.toAlgHom_apply,placeCell_apply]

theorem uk_cellGate (R : Gate α d) (m : ℕ) (hk : k ≤ L) :
    (cellGate R m).Uk k (r := L) =
      extend α (cellMap d m L).toAlgHom (R.Uk (r := m*L) (m*k)) := by
  induction k with
  | zero => rw [Nat.mul_zero,Gate.Uk,Gate.Uk,map_one]
  | succ k ih =>
    let p : Fin L := ⟨k,hk⟩
    have h := place_prefix R p (le_refl m)
    rw [R.Uk_eq_Ug] at h
    rw [(cellGate R m).Uk_succ hk,ih (by omega),Nat.mul_succ,Nat.add_comm]
    change R.Uk (m + m*k) (r := m*L) = _ at h
    rw [h,map_mul,cellMap_inCell]
    rfl

theorem ug_cellGate (R : Gate α d) (m L : ℕ) :
    (cellGate R m).Ug (r := L) =
      extend α (cellMap d m L).toAlgHom (R.Ug (r := m*L)) := by
  rw [← Gate.Uk_eq_Ug, ← Gate.Uk_eq_Ug,uk_cellGate R m le_rfl]

theorem sweep_cellGate (R : Gate α d) (X : Mat α) (m L : ℕ) :
    registerSweep (cellGate R m) X L =
      extend α (cellMap d m L).toAlgHom (registerSweep R X (m*L)) := by
  rw [registerSweep,registerSweep,ug_cellGate,map_mul,map_mul,extend_aux,
    extend_star _ (fun _ => (conjTranspose_reindex ..).symm)]

section Extension

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem extend_block (f : Mat ι →ₐ[ℂ] Mat κ) (X : PairM α ι) (a b : α) :
    block a b (extend α f X) = f (block a b X) := by
  rw [kron_decomp X]
  simp only [map_sum,map_smul,map_mul,extend_aux,extend_site,block_mul,block_aux,block_site,map_one]

theorem extend_ptrA (f : Mat ι →ₐ[ℂ] Mat κ) (X : PairM α ι) :
    ptrA (extend α f X) = f (ptrA X) := by
  rw [ptrA_blocks,ptrA_blocks,map_smul,map_sum]
  simp only [extend_block]

theorem extend_vertexMoment (f : Mat ι →ₐ[ℂ] Mat κ) (X : PairM α ι) (Z : Mat α) :
    vertexMoment (extend α f X) Z = f (vertexMoment X Z) := by
  rw [vertexMoment_apply,vertexMoment_apply,← extend_ptrA,map_mul,extend_aux]

theorem extend_contract (f : Mat ι →ₐ[ℂ] Mat κ) (hf : ∀ Y, ntr (f Y) = ntr Y)
    (X : PairM α ι) (P : Mat ι) : contract (f P) (extend α f X) = contract P X := by
  ext a b
  rw [contract_apply,contract_apply,extend_block,← map_mul,hf]

end Extension

theorem vertexMoment_cellGate (R : Gate α d) (X Z : Mat α) (m L : ℕ) :
    vertexMoment (registerSweep (cellGate R m) X L) Z =
      cellMap d m L (vertexMoment (registerSweep R X (m*L)) Z) := by
  rw [sweep_cellGate,extend_vertexMoment]
  rfl

theorem cellMap_ntr (Y : ChainOp d (m*L)) : ntr (cellMap d m L Y) = ntr Y := by
  rw [ntr,ntr,Fintype.card_congr (pack d m L).symm]
  exact congrArg (_ * ·) (Equiv.sum_comp (pack d m L).symm (fun i => Y i i))

theorem contract_cellGate (R : Gate α d) (X : Mat α) (m L : ℕ) (P : ChainOp d (m*L)) :
    contract (cellMap d m L P) (registerSweep (cellGate R m) X L) =
      contract P (registerSweep R X (m*L)) := by
  rw [sweep_cellGate]
  exact extend_contract (cellMap d m L).toAlgHom (fun Y => cellMap_ntr Y)
    (registerSweep R X (m*L)) P

end Kpz.Yangian.Cells
