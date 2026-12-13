import Kpz.Profile.ScatterHighProjector
import Kpz.LaxFamily.PermAux

/-!
# The central character of a rectangular representation

The identity on the physical space acts centrally on the rectangular
module. Its eigenvalue is the number of boxes, as can be seen by testing
against the highest line. Taking normalized traces then determines the
common mean of the diagonal generators.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily

namespace Kpz.Profile.Scatter.RectangleModule

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d a s : ℕ}
  (R : RectangleModule ι d a s)

lemma action_unit (i j : Fin d) : R.action (Matrix.single j i 1) = R.X i j := by
  rw [R.action_single, one_smul]

lemma action_one (ha : a ≤ d) :
    R.action 1 = ((a : ℂ) * s) • (1 : Matrix ι ι ℂ) := by
  obtain ⟨c, hc⟩ := R.commutant (R.action 1) fun i j => by
    rw [← R.action_unit, commute_iff_eq, ← sub_eq_zero, ← R.action_bracket,
      Matrix.one_mul, Matrix.mul_one, sub_self, map_zero]
  have g := R.moment_high 1
  rw [hc, Matrix.mul_smul, Matrix.mul_one, trace_smul, R.trace_highProjector,
    smul_eq_mul, mul_one, Matrix.mul_one, trace_firstBlock ha, mul_comm (s : ℂ)] at g
  rwa [g] at hc

lemma sum_diagonal (ha : a ≤ d) :
    ∑ i, R.X i i = ((a : ℂ) * s) • (1 : Matrix ι ι ℂ) := by
  rw [← R.action_one ha]
  change _ = contract (1 : Matrix (Fin d) (Fin d) ℂ) R.X
  simp [contract, Matrix.one_apply]

lemma ntr_bracket (A B C : Matrix ι ι ℂ) :
    ntr ((A * B - B * A) * C) = ntr (B * (C * A - A * C)) := by
  rw [Matrix.sub_mul, Matrix.mul_sub, ntr_sub, ntr_sub, Matrix.mul_assoc,
    ntr_mul_comm A, Matrix.mul_assoc, Matrix.mul_assoc]

lemma ntr_diagonal_eq (i j : Fin d) : ntr (R.X i i) = ntr (R.X j j) := by
  have h := ntr_comm_zero (R.X i j) (R.X j i)
  rw [R.bracket, ite_eq_left rfl, ite_eq_left rfl, ntr_sub, sub_eq_zero] at h
  exact h.symm

variable [Nonempty ι] [NeZero d]

lemma ntr_diagonal (ha : a ≤ d) (i : Fin d) :
    ntr (R.X i i) = (a : ℂ) * s / d := by
  have h := congrArg ntr (R.sum_diagonal ha)
  rw [ntr_sum, ntr_smul, ntr_one, mul_one] at h
  simp_rw [fun j => R.ntr_diagonal_eq j i] at h
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact (eq_div_iff (by exact_mod_cast (NeZero.ne d) : (d : ℂ) ≠ 0)).mpr
    ((mul_comm _ _).trans h)

end Kpz.Profile.Scatter.RectangleModule
