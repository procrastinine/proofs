import Kpz.ThermalFlow.Grouping
import Kpz.ThermalRegister.GradedUniform
import Kpz.ThermalRegister.CellMarks

/-!
# Register transfer through a finite cell

Encoding a group of physical spins changes neither the action of an
individual matrix coefficient on the register nor its grade. At infinite
temperature the transfer through the cell is the corresponding power of
the one-site transfer in both orientations.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalCurrent Kpz.ThermalRegister
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker InnerProductSpace

namespace Kpz.ThermalFlow

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {d N n : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting N d}
    {A : Rep S.𝔤 α} {Sec : LaxData.Sectors A.T} {R : Gate α d}
    {g : Fin (Sec.k+1) → ℕ} {D : Fin (Sec.k+1) → ℝ}
    {m L : ℕ} [NeZero m] {ξ : Bond (d ^ m)} {β : ℝ}

open Kpz.Yangian.Cells Kpz.Rows.Finite Kpz.Singlet Kpz.Experiment

omit [NeZero m] [Nonempty α] [NeZero d] in
lemma block_cell (Z : Joint α d (m*L)) (a b : Cfg (d^m) L) :
    blkM (Cells.extend α (cellMap d m L).toAlgHom Z) a b =
      blkM Z ((pack d m L).symm a) ((pack d m L).symm b) := by
  ext i j
  exact congrArg (fun Y => Y a b) (extend_block (cellMap d m L).toAlgHom Z i j)

omit [NeZero m] [Nonempty α] [NeZero d] in
lemma cell_conjugation (Z : Joint α d (m*L)) (X : Mat α) :
    vcj (Cells.extend α (cellMap d m L).toAlgHom Z) X =
      Cells.extend α (cellMap d m L).toAlgHom (vcj Z X) := by
  rw [vcj_apply,vcj_apply,map_mul,map_mul,← auxHom_apply,← auxHom_apply,extend_aux,
    extend_star _ (fun _ => (conjTranspose_reindex ..).symm)]

omit [NeZero m] [Nonempty α] in
theorem cell_grades (h : Graded (A:=A) Sec g D R.R) (L : ℕ) :
    Graded (A:=A) Sec g D ((cellGate R m).Ug (r:=L)) := by
  have ht := h.row (n:=m*L)
  rw [ug_cellGate]
  constructor
  · intro i j hij X a b
    rw [cell_conjugation,block_cell]
    exact ht.forward i j hij X _ _
  · intro i j hij X a b
    rw [← extend_star _ (fun _ => (conjTranspose_reindex ..).symm),cell_conjugation,block_cell]
    exact ht.backward i j hij X _ _
  intro i j hij X Y a b
  rw [← extend_star _ (fun _ => (conjTranspose_reindex ..).symm),cell_conjugation,block_cell,
    cell_conjugation,block_cell]
  exact ht.pair i j hij X Y _ _

omit [NeZero m] [Nonempty α] [NeZero d] in
lemma trR_cells (Z : Joint α d (m*L)) :
    trR (Cells.extend α (cellMap d m L).toAlgHom Z) = trR Z := by
  ext a b
  rw [trace_block,trace_block,extend_block]
  exact cellMap_ntr _

omit [NeZero m] [Nonempty α] [NeZero d] in
lemma lift_cells (Z : Joint α d (m*L)) (F : Module.End ℂ (Mat α)) :
    liftL F (Cells.extend α (cellMap d m L).toAlgHom Z) =
      Cells.extend α (cellMap d m L).toAlgHom (liftL F Z) := by
  exact blkM_ext fun a b => by rw [blkM_liftL,block_cell,block_cell,blkM_liftL]

omit [NeZero m] [Nonempty α] [NeZero d] in
lemma transfer_cells (Z : Joint α d (m*L)) :
    transfer (Cells.extend α (cellMap d m L).toAlgHom Z) 1 = transfer Z 1 := by
  refine LinearMap.ext fun F => LinearMap.ext fun X => ?_
  rw [transfer_apply,transfer_apply,cell_conjugation,lift_cells,map_one,map_one,
    Matrix.mul_one,Matrix.mul_one,vadj_apply,vadj_apply,← map_mul,
    ← extend_star _ (fun _ => (conjTranspose_reindex ..).symm),← map_mul,trR_cells]

omit [NeZero m] [Nonempty α] in
theorem symmetric_cells (hc : ∀ i, ξ.Conserves (cellSpin (S.V.T i) m))
    (hr : Rotates R A S.V) (β : ℝ) : SymmetricBlocks A ξ β (cellGate R m) := by
  have h := ConservedRotations.cell hc hr
  constructor
  · intro j
    exact ⟨(cellGate R m).Ug_unitary.1,state_positive ..,state_normalized ..,
      fun b => sumSpin (cellSpin (S.V.T b) m) (j+1),
      fun b => sweep_commutes (h.rotates b) _, fun b => state_invariant ξ β (hc b) j⟩
  intro js
  exact ⟨(cellGate R m).Ug_unitary.1,(chain ξ β js).nonneg,(chain ξ β js).normalized,
    fun b => sumSpin (cellSpin (S.V.T b) m) (chain ξ β js).len,
    fun b => sweep_commutes (h.rotates b) _,
    fun b => Response.Cell.rotated_chain ξ (cellGate R m) β js _ _ (hc b) (h.rotates b)⟩

end Kpz.ThermalFlow
