import Kpz.ThermalCells.CellSweep
import Kpz.ThermalTransport.TrainCost
import Kpz.Rows.Commute

/-!
# Quantitative bounds and commutation under grouping

The physical channel of a cell equals the microscopic channel after
relabelling. Its commutation with another row and the cost of moving a
spin through a bounded cell follow before taking any thermal limits.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalCurrent Kpz.ThermalState Kpz.ThermalTransport.Auxiliary
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Cells

variable {α γ : Type} [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]
    {d m L k : ℕ}

lemma uk_sub_one (R : Gate α d) [NeZero d] [Nonempty α] (hk : k ≤ L) :
    ‖R.Uk k (r := L) - 1‖ ≤ (k:ℝ) * ‖R.R - 1‖ := by
  induction k with
  | zero => simp [Gate.Uk]
  | succ k ih =>
    let i : Fin L := ⟨k,hk⟩
    let F : PairM α (Fin d) →⋆ₐ[ℂ] PairM α (Cfg d L) :=
      { thA i with map_star' := fun X => thA_conjTranspose i X }
    have h := NonUnitalStarAlgHom.norm_apply_le F (R.R - 1)
    rw [map_sub,map_one] at h
    have h' : ‖R.Rg i - 1‖ ≤ ‖R.R-1‖ := h
    rw [R.Uk_succ hk,show R.Rg i * R.Uk k - 1 =
      (R.Rg i - 1) * R.Uk k + (R.Uk k - 1) by rw [Matrix.sub_mul,Matrix.one_mul]; abel]
    refine (norm_add_le ..).trans ((add_le_add (norm_mul_le ..) (ih (by omega))).trans ?_)
    rw [norm_unitary (R.Uk_unitary k).1, mul_one,Nat.cast_succ,add_mul,one_mul,add_comm]
    exact add_le_add le_rfl h'

theorem cellGate_sub_one (R : Gate α d) (m : ℕ) [NeZero d] [Nonempty α] :
    ‖(cellGate R m).R - 1‖ ≤ (m:ℝ) * ‖R.R - 1‖ := by
  let F : PairM α (Cfg d m) →⋆ₐ[ℂ] PairM α (Fin (d^m)) :=
    { encodeRegister α d m with map_star' := fun X => encodeRegister_star X }
  have h := NonUnitalStarAlgHom.norm_apply_le F (R.Uk m - 1)
  rw [map_sub,map_one,R.Uk_eq_Ug] at h
  exact h.trans (by rw [← Gate.Uk_eq_Ug]; exact uk_sub_one R le_rfl)

theorem tcu_cellGate (R : Gate α d) (X : ChainOp d (m*L)) :
    (cellGate R m).TcU (cellMap d m L X) = cellMap d m L (R.TcU X) := by
  rw [Gate.TcU,Gate.TcU,ug_cellGate]
  change _ = (cellMap d m L).toAlgHom (ptrA _)
  rw [← extend_ptrA,map_mul,map_mul,extend_site,extend_star _ (fun _ => (conjTranspose_reindex ..).symm)]
  rfl

theorem iterate_cellGate (R : Gate α d) (X : ChainOp d (m*L)) (k : ℕ) :
    ((cellGate R m).TcU^[k]) (cellMap d m L X) = cellMap d m L ((R.TcU^[k]) X) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih,tcu_cellGate,Function.iterate_succ_apply']

theorem commuting_cells [NeZero d] [Nonempty α] [Nonempty γ]
    (R : Gate α d) (S : Gate γ d)
    (h : ∀ (n : ℕ) (X : ChainOp d n), R.TcU (S.TcU X) = S.TcU (R.TcU X)) (m : ℕ) :
    (cellGate R m).Trow * (cellGate S m).Trow = (cellGate S m).Trow * (cellGate R m).Trow := by
  apply Trow_comm_of_TcU
  intro L X
  obtain ⟨Y,rfl⟩ := (cellMap d m L).surjective X
  rw [tcu_cellGate,tcu_cellGate,tcu_cellGate,tcu_cellGate,h]

end Kpz.Yangian.Cells
