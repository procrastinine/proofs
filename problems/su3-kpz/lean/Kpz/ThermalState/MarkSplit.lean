import Kpz.ThermalState.MarkLimit

/-!
# Splitting total and ordered charges at a block boundary

The ordered charge on a concatenation contains its two internal
charges and one cross term. That term is a product of a total spin
on each side, with the Lie bracket in the first factor.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState.Block
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
open Kpz.Rows Kpz.Experiment
variable {N d n m : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} [NeZero d] {η : Bond d} {h : Two d} {σ : ℝ}

/-- Total spin of an interval in a given direction. -/
def sumSpin (q : One d) (n : ℕ) := ∑ i : Fin n, loc i q

/-- Ordered two-letter sum for a fixed pair of matrices. -/
def pairSum (p q : One d) (n : ℕ) := ∑ i : Fin n, left i p * loc i q

abbrev front (n m : ℕ) := padL d 0 (n+m) 0 n
abbrev back (n m : ℕ) := padL d 0 (n+m) n m

theorem front_mul (m : ℕ) (A B : Obs d n) :
    front n m (A*B) = front n m A * front n m B := padL_mul (by omega) 0 A B

theorem back_mul (n : ℕ) (A B : Obs d m) :
    back n m (A*B) = back n m A * back n m B := padL_mul le_rfl 0 A B

theorem front_loc (m : ℕ) (i : Fin n) (q : One d) :
    front n m (loc i q) = loc (Fin.castAdd m i) q :=
  padL_loc (by omega) _ _ _ (by simp) _

theorem back_loc (n : ℕ) (j : Fin m) (q : One d) :
    back n m (loc j q) = loc (Fin.natAdd n j) q :=
  padL_loc le_rfl _ _ _ rfl _

theorem commute_parts (P : Obs d n) (Q : Obs d m) :
    Commute (front n m P) (back n m Q) :=
  commute_separate (prefix_before _) (pad_after _)

theorem split_spin (q : One d) (n m : ℕ) :
    sumSpin q (n+m) = front n m (sumSpin q n) + back n m (sumSpin q m) := by
  unfold sumSpin
  rw [Fin.sum_univ_add, map_sum, map_sum]
  simp only [front_loc, back_loc]

omit [NeZero d] in
theorem left_eq (i : Fin n) (p : One d) : left i p = ∑ j, if j < i then loc j p else 0 := by
  rw [left, ← sum_filter]
  have he : (univ.filter fun j => j < i) = Iio i := by ext; simp
  rw [he]

theorem front_left (i : Fin n) (p : One d) (m : ℕ) :
    left (Fin.castAdd m i) p = front n m (left i p) := by
  have hr (j : Fin m) : ¬ Fin.natAdd n j < Fin.castAdd m i := by
    simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd]; omega
  rw [left_eq, Fin.sum_univ_add, left_eq, map_sum]
  simp only [hr, ite_false, sum_const_zero, add_zero]
  refine sum_congr rfl fun j _ => ?_
  have he : Fin.castAdd m j < Fin.castAdd m i ↔ j < i := Iff.rfl
  by_cases hj : j < i
  · rw [ite_eq_left (he.mpr hj), ite_eq_left hj, front_loc]
  · rw [ite_eq_right (mt he.mp hj), ite_eq_right hj, map_zero]

theorem back_left (j : Fin m) (p : One d) (n : ℕ) :
    left (Fin.natAdd n j) p = front n m (sumSpin p n) + back n m (left j p) := by
  have hl (i : Fin n) : Fin.castAdd m i < Fin.natAdd n j := by
    simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd]; omega
  rw [left_eq, Fin.sum_univ_add, left_eq, sumSpin, map_sum, map_sum]
  simp only [hl, ite_true, apply_ite, map_zero, front_loc, back_loc,
    Fin.natAdd_lt_natAdd_iff]

theorem tensor_eq (P : Obs d n) (Q : Obs d m) :
    tensor P Q = front n m P * back n m Q := rfl

theorem split_pair (p q : One d) (n m : ℕ) :
    pairSum p q (n+m) =
      front n m (pairSum p q n) + back n m (pairSum p q m) +
      tensor (sumSpin p n) (sumSpin q m) := by
  rw [pairSum, Fin.sum_univ_add]
  simp only [front_left, back_left, Matrix.add_mul, sum_add_distrib]
  rw [pairSum, pairSum, tensor_eq, show sumSpin q m = ∑ i : Fin m, loc i q from rfl,
    map_sum, map_sum, map_sum, Finset.mul_sum]
  simp only [front_mul, back_mul, front_loc, back_loc]
  abel

theorem split_ordered (V : Rep G (Fin d)) (q : One d) (n m : ℕ) :
    ordered V q (n+m) = front n m (ordered V q n) + back n m (ordered V q m) +
      -Complex.I • ∑ a, tensor (sumSpin (adM (V.T a) q) n) (sumSpin (V.T a) m) := by
  have ho (k : ℕ) : ordered V q k = -Complex.I • ∑ a, pairSum (adM (V.T a) q) (V.T a) k := rfl
  rw [ho, ho, ho]
  simp only [split_pair, sum_add_distrib, map_smul, map_sum, smul_add]

end Kpz.ThermalState.Block
