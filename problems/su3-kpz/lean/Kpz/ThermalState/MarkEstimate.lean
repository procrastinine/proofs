import Kpz.ThermalState.MarkLocal

/-!
# Absolute moments for charge insertions

A total spin costs at most one power of the marked interval length
and an ordered charge costs two. The positive conditional density
allows the two-site test to be bounded in operator norm, before
summing over the block lengths.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState.Block
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
open Kpz.Rows Kpz.Experiment
variable {N d n m : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} [NeZero d] {η : Bond d} {h : Two d} {σ : ℝ}

theorem norm_loc_sum (q : One d) (s : Finset (Fin n)) :
    ‖∑ i ∈ s, loc i q‖ ≤ ‖q‖ * n := by
  have hc : s.card ≤ n := (card_le_univ s).trans_eq (Fintype.card_fin _)
  refine (norm_sum_le_of_le s fun i _ => norm_loc_op_le i q).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_comm ‖q‖]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (norm_nonneg _)

theorem spin_norm (q : One d) (n : ℕ) : ‖sumSpin q n‖ ≤ ‖q‖ * (n:ℝ)^1 := by
  rw [pow_one]; exact norm_loc_sum q _

theorem pair_norm (p q : One d) (n : ℕ) :
    ‖pairSum p q n‖ ≤ ‖p‖ * ‖q‖ * (n:ℝ)^2 := by
  have ht (i : Fin n) : ‖left i p * loc i q‖ ≤ (‖p‖ * n) * ‖q‖ :=
    (norm_mul_le _ _).trans (mul_le_mul (norm_loc_sum p _) (norm_loc_op_le i q)
      (norm_nonneg _) (by positivity))
  refine (norm_sum_le_of_le univ fun i _ => ht i).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

def orderedCost (V : Rep G (Fin d)) (q : One d) :=
  ∑ a, ‖adM (V.T a) q‖ * ‖V.T a‖

theorem ordered_norm (V : Rep G (Fin d)) (q : One d) (n : ℕ) :
    ‖ordered V q n‖ ≤ orderedCost V q * (n:ℝ)^2 := by
  change ‖-Complex.I • ∑ a, pairSum (adM (V.T a) q) (V.T a) n‖ ≤ _
  rw [norm_smul, norm_neg, Complex.norm_I, one_mul, orderedCost, Finset.sum_mul]
  exact norm_sum_le_of_le _ fun a _ => pair_norm _ _ _

variable (η : Bond d) (β : ℝ) (A : Obs d 2) {B : ∀ n, Obs d n} {C : ℝ} {k : ℕ}

theorem markedPair_norm (hB : ∀ n, ‖B n‖ ≤ C * (n:ℝ)^k) (m : Mark) :
    ‖markedPair η β A B m‖ ≤ (‖A‖ * C) * (Mark.width m:ℝ)^k := by
  rw [mul_assoc]
  exact (state_estimate (Mark.nonnegative η β m) (Mark.normalized η β m) _).trans
    ((norm_mul_le _ _).trans (mul_le_mul (norm_padL_le (Mark.bounds m) 0 A)
      (hB _) (norm_nonneg _) (norm_nonneg _)))

theorem markedPair_moment (L : Law) (hB : ∀ n, ‖B n‖ ≤ C * (n:ℝ)^k) (j : ℕ) :
    Summable (fun m => L.mark m * (Mark.width m:ℝ)^j * ‖markedPair η β A B m‖) := by
  apply ((L.mark_moment (j+k)).mul_left (‖A‖*C)).of_nonneg_of_le
  · exact fun m => mul_nonneg (mul_nonneg (L.mark_pos m).le (by positivity)) (norm_nonneg _)
  · intro m
    exact (mul_le_mul_of_nonneg_left (markedPair_norm η β A hB m)
      (mul_nonneg (L.mark_pos m).le (by positivity : 0 ≤ (Mark.width m:ℝ)^j))).trans_eq
      (by rw [pow_add]; ring)

end Kpz.ThermalState.Block
