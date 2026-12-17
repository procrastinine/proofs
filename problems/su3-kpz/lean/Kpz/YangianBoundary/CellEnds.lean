import Kpz.YangianBoundary.PrefixOrder
import Kpz.YangianBoundary.TwistSupport
import Kpz.YangianEnergy.OpenComparison
import Kpz.Yangian.Reflected

/-!
# The two endpoint terms of an open chain of cells

The grouped Hamiltonian omits an initial cell before reflection.
Subtracting the corresponding short-chain commutator cancels the
left endpoint exactly. The two surviving operators each fit within
one cell after the change of basis.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.BoundaryRow

open Periodic Kpz.Experiment

variable {N d L : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ) (μ : ℝ)


open Kpz.Setting Cells

variable {m n : ℕ}

omit [NeZero d] in
lemma reflected_avoid {X : Obs d L} (i : Fin L) (hi : (siteMU i.rev).Comm X) :
    (siteMU i).Comm (permutation Fin.revPerm X) := by
  intro a b
  have e := congrArg (permutation Fin.revPerm) (hi a b)
  have ht : permutation Fin.revPerm (loc i.rev (eu a b)) = loc i (eu a b) := by
    rw [show permutation Fin.revPerm (loc i.rev (eu a b)) = loc i.rev.rev (eu a b) from
      permute_loc _ _ _,Fin.rev_rev]
  rwa [siteMU_E,map_mul,map_mul,ht,← siteMU_E] at e

lemma grouped_left {X : Obs d (m*(n+1))} (hx : After (m*n) X) :
    Before 1 (groupedReflection m (n+1) X) := by
  intro i hi
  apply cell_avoid
  intro a
  apply reflected_avoid
  apply hx
  rw [Fin.val_rev,index_val,Nat.mul_succ]
  have : 0 < m*n := Nat.mul_pos (Nat.zero_lt_of_lt a.isLt) (by omega)
  have : m ≤ m*i.val := Nat.le_mul_of_pos_right m hi
  omega

lemma grouped_right {X : Obs d (m*(n+1))} (hx : Before m X) :
    After n (groupedReflection m (n+1) X) := by
  intro i hi
  apply cell_avoid
  intro a
  apply reflected_avoid
  apply hx
  rw [Fin.val_rev,index_val,Nat.mul_succ]
  have h := Nat.mul_le_mul_left m hi
  rw [Nat.mul_succ] at h
  omega

omit [NeZero d] in
lemma grouped_norm (X : Obs d (m*L)) : ‖groupedReflection m L X‖ = ‖X‖ := by
  change ‖reindex (pack d m L) (pack d m L)
    (reindex (permute d Fin.revPerm) (permute d Fin.revPerm) X)‖ = _
  rw [reindex_norm,reindex_norm]

end Kpz.Yangian.BoundaryRow

namespace Kpz.Yangian.RationalSquare

open Kpz.Setting Cells Periodic

variable {N d m n : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {c : Flows} (hc : width c + 1 ≤ m) (v : Fin N → ℝ) (β : ℝ)

open BoundaryRow

def leftTerm (c : Flows) (m n : ℕ) [NeZero m] :=
  groupedReflection m (edges n+1) (far Q (m*(edges n+1)) c (V.act v))

def rightTerm (c : Flows) (m n : ℕ) [NeZero m] :=
  groupedReflection m (edges n+1) (padL d 0 (m*(edges n+1)) 0 m (far Q m c (V.act v)))

include hc in
lemma leftTerm_bounds (n : ℕ) :
    Before 1 (Q.leftTerm v c m n) ∧ ‖Q.leftTerm v c m n‖ ≤ farCost Q c (V.act v) := by
  have h : width c + 2 ≤ m*(edges n+1) := by
    rw [Nat.mul_succ]
    have := Nat.le_mul_of_pos_right m (show 0 < edges n by unfold edges; omega)
    have := NeZero.pos m
    omega
  constructor
  · exact grouped_left ((far_after Q h _).weaken (by rw [Nat.mul_succ]; omega))
  rw [leftTerm,grouped_norm]
  exact far_norm Q h _

lemma rightTerm_bounds (c : Flows) (m n : ℕ) [NeZero m] :
    After (edges n) (Q.rightTerm v c m n) ∧ ‖Q.rightTerm v c m n‖ ≤ ‖far Q m c (V.act v)‖ := by
  constructor
  · apply grouped_right
    simpa only [zero_add] using
      pad_before (n:=m*(edges n+1)) (o:=0) (far Q m c (V.act v))
  rw [rightTerm,grouped_norm]
  exact Kpz.Experiment.norm_padL_le (by rw [Nat.mul_succ]; omega) ..

theorem cell_order_derivative (hn : 1 ≤ n) :
    spinDeriv (chainH (Q.cellEnergy hc) n) (cellOrder (V:=V) v m n) =
      (2:ℂ) • (Q.leftTerm v c m n - Q.rightTerm v c m n) := by
  let L := edges n+1
  let H := retained Q v c m (m*L)
  let Y := ordered V (V.act v) (m*L)
  have hh : groupedReflection m L H = chainH (Q.cellEnergy hc) n := by
    rw [chainH,HZ_all]
    exact retained_grouped Q v (Nat.le_of_succ_le hc) (by unfold edges; omega)
  have hy : groupedReflection m L Y = -cellOrder (V:=V) v m n := by
    rw [groupedReflection,show permutation Fin.revPerm Y = -Y from rv_ordered V v _,map_neg]
    rfl
  have e : groupedReflection m L (spinDeriv H Y) =
      spinDeriv (groupedReflection m L H) (groupedReflection m L Y) := by
    simp only [groupedReflection,spinDeriv,map_smul,map_sub,map_mul]
  rw [hh,hy,show spinDeriv (chainH (Q.cellEnergy hc) n) (-cellOrder (V:=V) v m n) =
      -spinDeriv (chainH (Q.cellEnergy hc) n) (cellOrder (V:=V) v m n) by
      rw [spinDeriv,spinDeriv,Matrix.mul_neg,Matrix.neg_mul,← smul_neg,neg_sub_neg,neg_sub]]
      at e
  have h : m ≤ m*L := Nat.le_mul_of_pos_right m (Nat.succ_pos _)
  rw [show spinDeriv H Y = _ from retained_ordered Q v h (show width c < m by omega)] at e
  rw [← neg_eq_iff_eq_neg.mpr e,groupedReflection,map_smul,map_sub,map_smul,map_sub,← smul_neg,neg_sub]
  rfl

end Kpz.Yangian.RationalSquare
