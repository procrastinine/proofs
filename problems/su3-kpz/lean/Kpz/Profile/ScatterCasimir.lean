import Kpz.Profile.ScatterDiagonal
import Kpz.Profile.ScatterTwoEigenvalues

/-!
# Determining the normalization from the rectangular square

The central character and the quadratic identity provide two linear
equations for the covariance of diagonal generators. Their solution
fixes the trace pairing on every traceless matrix.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily

namespace Kpz.Profile.Scatter.RectangleModule

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {d a s : ℕ} [NeZero d]
  (R : RectangleModule ι d a s) (ha : a ≤ d) (i k : Fin d) (hk : i ≠ k)

include hk

lemma entry_pair (j : Fin d) :
    ntr (R.X i j * R.X j i) = R.slope i k + if i = j then R.cross i k else 0 := by
  rw [← R.action_unit j i]
  by_cases h : i = j
  · subst j
    rw [R.diagonal_pair i k hk, trace_single_eq_same]
    simp
  rw [R.off_pair i j k hk h]
  simp [h]

include ha

lemma sum_pair_scalar :
    ((a : ℂ) * s) ^ 2 = d * (R.slope i k + d * R.cross i k) := by
  have g := R.diagonal_pair i k hk 1
  rw [R.action_one ha, Matrix.mul_smul, Matrix.mul_one, ntr_smul, R.ntr_diagonal ha,
    Matrix.one_apply_eq, mul_one, trace_one, Fintype.card_fin] at g
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  rw [← mul_div_assoc, div_eq_iff hd] at g
  rw [sq, g]
  ring

lemma sum_pair_square :
    (d : ℂ) * (d * R.slope i k + R.cross i k) =
      ((s : ℂ) - a) * (a * s) + d * (a * s) := by
  have g := congrArg (fun A => ntr (A i i)) (R.square ha)
  simp only [Matrix.mul_apply, ntr_sum, R.entry_pair i k hk, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    ntr_add, ntr_smul, ntr_one, mul_one, R.ntr_diagonal ha] at g
  rw [g, mul_add, mul_comm (d : ℂ) (((s : ℂ) - a) * _), mul_assoc ((s : ℂ) - a),
    div_mul_cancel₀ _ (by exact_mod_cast NeZero.ne d : (d : ℂ) ≠ 0)]

omit ha hk in
/-- The coefficient of the ordinary trace form on traceless site matrices. -/
def traceFactor (d a s : ℕ) : ℝ :=
  a * (s : ℝ) * (d - (a : ℝ)) * (d + (s : ℝ)) / (d * ((d : ℝ) ^ 2 - 1))

lemma slope_value (hd : 2 ≤ d) : R.slope i k = (traceFactor d a s : ℂ) := by
  have hd₀ : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have hd₂ : (d : ℂ) ^ 2 - 1 ≠ 0 := by
    refine sub_ne_zero.mpr ?_
    exact_mod_cast (show d ^ 2 ≠ 1 by nlinarith)
  rw [traceFactor]
  push_cast
  rw [eq_div_iff (mul_ne_zero hd₀ hd₂)]
  linear_combination R.sum_pair_scalar ha i k hk + (d : ℂ) * R.sum_pair_square ha i k hk

omit hk in
lemma ntr_entry (hd : 2 ≤ d) {M : Matrix (Fin d) (Fin d) ℂ}
    (ht : trace M = 0) (i j : Fin d) :
    ntr (R.X i j * R.action M) = (traceFactor d a s : ℂ) * M i j := by
  have : Nontrivial (Fin d) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using (show 1 < d from hd))
  obtain ⟨l, hl⟩ := exists_ne i
  rw [← R.slope_value ha i l hl.symm hd]
  by_cases h : i = j
  · subst j
    rw [R.diagonal_pair i l hl.symm, ht, mul_zero, add_zero]
  exact R.off_pair i j l hl.symm h M

omit hk in
lemma ntr_action (hd : 2 ≤ d) {M : Matrix (Fin d) (Fin d) ℂ}
    (ht : trace M = 0) (Y : Matrix (Fin d) (Fin d) ℂ) :
    ntr (R.action Y * R.action M) = (traceFactor d a s : ℂ) * trace (Y * M) := by
  induction Y using Matrix.induction_on' with
  | h_zero => simp [ntr]
  | h_add Y Z hy hz =>
    rw [map_add, Matrix.add_mul, ntr_add, hy, hz, Matrix.add_mul, trace_add, mul_add]
  | h_std_basis j i c =>
    rw [R.action_single, Matrix.smul_mul, ntr_smul, R.ntr_entry ha hd ht,
      Matrix.trace_single_mul, smul_eq_mul]
    ring

end Kpz.Profile.Scatter.RectangleModule
