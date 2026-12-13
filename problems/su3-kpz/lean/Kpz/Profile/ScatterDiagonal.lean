import Kpz.Profile.ScatterCentral

/-!
# The diagonal part of the rectangular covariance

Cyclicity of the trace makes a diagonal generator orthogonal to every
off-diagonal one. The covariance with any other diagonal generator is
independent of its index, by commuting two opposite matrix units.
These two observations determine the full bilinear form up to two
constants.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily

namespace Kpz.Profile.Scatter.RectangleModule

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d a s : ℕ}
  (R : RectangleModule ι d a s)

lemma diag_comm (i j : Fin d) : R.X i i * R.X j j - R.X j j * R.X i i = 0 := by
  rw [R.bracket]
  by_cases h : i = j
  · subst j
    simp
  simp [h, Ne.symm h]

lemma diagonal_off (i j k : Fin d) (h : j ≠ k) : ntr (R.X i i * R.X j k) = 0 := by
  have g := ntr_bracket (R.X j j) (R.X i i) (R.X j k)
  rw [R.diag_comm, Matrix.zero_mul, R.bracket, ite_eq_left rfl, ite_eq_right h,
    sub_zero] at g
  exact g.symm.trans (ntr_eq_zero_of_trace _ (trace_zero ι ℂ))

lemma diagonal_other (i j k : Fin d) (hj : i ≠ j) (hk : i ≠ k) :
    ntr (R.X i i * R.X j j) = ntr (R.X i i * R.X k k) := by
  have g := ntr_bracket (R.X j k) (R.X i i) (R.X k j)
  rw [R.bracket, ite_eq_right hj.symm, ite_eq_right hk, sub_zero, Matrix.zero_mul,
    R.bracket, ite_eq_left rfl, ite_eq_left rfl, Matrix.mul_sub, ntr_sub,
    ntr_eq_zero_of_trace _ (trace_zero ι ℂ)] at g
  exact sub_eq_zero.mp g.symm

def cross (i k : Fin d) := ntr (R.X i i * R.X k k)
def slope (i k : Fin d) := R.cross i i - R.cross i k

lemma diagonal_pair (i k : Fin d) (hk : i ≠ k) (M : Matrix (Fin d) (Fin d) ℂ) :
    ntr (R.X i i * R.action M) = R.slope i k * M i i + R.cross i k * trace M := by
  induction M using Matrix.induction_on' with
  | h_zero => simp [ntr]
  | h_add M N hm hn =>
    rw [map_add, Matrix.mul_add, ntr_add, hm, hn, Matrix.add_apply, trace_add, mul_add,
      mul_add]
    ring
  | h_std_basis j l c =>
    rw [R.action_single, Matrix.mul_smul, ntr_smul]
    by_cases h : j = l
    · subst l
      rw [trace_single_eq_same]
      by_cases g : i = j
      · subst j
        rw [Matrix.single_apply, ite_eq_left (And.intro rfl rfl), slope, cross, cross]
        ring
      rw [R.diagonal_other i j k g hk, Matrix.single_apply, ite_eq_right
        (show ¬ (j = i ∧ j = i) from fun x => g x.1.symm), cross]
      ring
    rw [R.diagonal_off i l j (Ne.symm h), trace_single_eq_of_ne _ _ _ h,
      Matrix.single_apply, ite_eq_right (show ¬ (j = i ∧ l = i) from
      fun x => h (x.1.trans x.2.symm))]
    ring

lemma off_pair (i j k : Fin d) (hk : i ≠ k) (hj : i ≠ j)
    (M : Matrix (Fin d) (Fin d) ℂ) :
    ntr (R.X i j * R.action M) = R.slope i k * M i j := by
  have g := ntr_bracket (R.X i j) (R.X i i) (R.action M)
  rw [R.bracket, ite_eq_left rfl, ite_eq_right hj, sub_zero] at g
  have he : R.action M * R.X i j - R.X i j * R.action M =
      R.action (M * Matrix.single j i 1 - Matrix.single j i 1 * M) := by
    rw [R.action_bracket, R.action_unit]
  rw [g, he, R.diagonal_pair i k hk, trace_sub, trace_mul_comm M, sub_self, mul_zero,
    add_zero, Matrix.sub_apply, Matrix.mul_single_apply_same, Matrix.single_mul_apply_of_ne (c := (1 : ℂ)) j i i i hj,
    mul_one, sub_zero]

end Kpz.Profile.Scatter.RectangleModule
