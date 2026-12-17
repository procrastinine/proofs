import Kpz.ThermalDefect.Sweep
import Kpz.ThermalCells.HierarchyTrain

/-!
# A local relation suffices to transport an insertion

The local relation for a cell gives the exact identity for every
interval, before symmetrizing any term. This form of the identity
admits complex continuation and is linear in the interaction.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalDefect

variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α]
    {η θ : Bond d} {R X Y : Term α d}


def exitTerm (R X : Term α d) := R * X * Ring.inverse R

structure Through (η : Bond d) (R X : Term α d) : Prop where
  invertible : IsUnit R
  interval : ∀ n, SemiconjBy (sweep R (n+1))
    (inserted η X n) (outgoing η (exitTerm R X) n)

namespace Through

lemma passage (h : Through η R X) : Passage η R X (exitTerm R X) :=
  ⟨h.invertible, Eventually.of_forall h.interval⟩

theorem of_relation {U : Gate α d} {h : PairM (Fin d) (Fin d)}
    (he : η.h = toCfg h) (hr : TraceTrain.Relation h U ((-Complex.I) • (U.R * X))) :
    Through η U.R X := by
  have hi : IsUnit U.R := isUnit_iff_exists_inv.mpr ⟨U.Rᴴ, U.unit_right⟩
  have hi' : Ring.inverse U.R = U.Rᴴ := by
    calc
      _ = Ring.inverse U.R * (U.R * U.Rᴴ) := by rw [U.unit_right, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, Ring.inverse_mul_cancel _ hi, Matrix.one_mul]
  refine ⟨hi, fun n => ?_⟩
  have e := hr.interval he n
  rw [ad_apply, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc U.Rᴴ,
    U.unit_left, Matrix.one_mul, map_smul, map_smul, Matrix.smul_mul, Matrix.mul_smul,
    neg_smul, neg_smul, neg_sub_neg, ← smul_sub] at e
  have e' := (smul_right_injective _ Complex.I_ne_zero) e
  rw [sub_eq_sub_iff_add_eq_add] at e'
  rw [inserted, outgoing, exitTerm, hi']
  unfold SemiconjBy
  rw [Matrix.mul_add, Matrix.add_mul, add_comm (sweep _ _ * free _ _ _)]
  exact e'.symm

theorem affine (h : Through η R X) (g : Through θ R Y) (t : ℝ) :
    Through (affineBond η θ t) R (X + (t:ℂ) • Y) := by
  refine ⟨h.invertible, fun n => ?_⟩
  have eq : outgoing (affineBond η θ t) (exitTerm R (X + (t:ℂ) • Y)) n =
      outgoing η (exitTerm R X) n + (t:ℂ) • outgoing θ (exitTerm R Y) n := by
    simp only [outgoing, free, affineBond_HZ, exitTerm, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, map_add, map_smul, smul_add]
    abel
  rw [← inserted_affine, eq]
  unfold SemiconjBy
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    (h.interval n).eq, (g.interval n).eq]

end Through

open Cells Cells.Displacement ThermalHierarchy Periodic

variable {N m : ℕ} [NeZero m] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
    {Q : RationalSquare V} {U : Gate α d} {K : ℝ → PairM α (Fin d)} {c : Flows}

theorem of_interchange (h : Intertwines Q U K) (hc : width c + 1 ≤ m) :
    Through (Q.cellEnergy hc) (cellGate U m).R (encodeRegister α d m (endCorrection Q K m c)) :=
  Through.of_relation rfl (h.relation (Nat.le_of_succ_le hc))

end Kpz.ThermalDefect
