import Kpz.Profile.ScatterRTTCovariance
import Kpz.Profile.ScatterCovariant

/-!
# Relative generators and the partial trace of a resolvent

Write Z for the sum and Y for the difference of two commuting
register actions. The partial trace over the physical site is
cyclic against Z on every covariant tensor. This gives an exact
relation between the partial traces of R and RY for a resolvent
R of Z, including the case of unequal widths.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset

namespace Kpz.Profile.Scatter.Ward

open Recovery

abbrev Tensor (ι : Type) (d : ℕ) := Matrix (Fin d) (Fin d) (Matrix ι ι ℂ)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
  {Z Y R N : Tensor ι d} {α δ y z : ℂ}

structure Pair (Z Y : Tensor ι d) (α δ y : ℂ) : Prop where
  linear : Brackets Z Z
  spin : Brackets Z Y
  mixed : ∀ i j k l, Y i j * Y k l - Y k l * Y i j =
    (if i = l then Z k j else 0) - (if k = j then Z i l else 0)
  square : Y * Y = α • 1 - Z * Z
  anti : Z * Y + Y * Z = (2*δ) • 1
  diag : trace Y = y • 1

structure Resolvent (Z R : Tensor ι d) (z : ℂ) : Prop where
  left : R * (Z - z • 1) = 1
  right : (Z - z • 1) * R = 1

lemma Resolvent.left' (h : Resolvent Z R z) : R * Z = 1 + z • R := by
  have he := h.left
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, sub_eq_iff_eq_add] at he
  exact he

lemma Resolvent.right' (h : Resolvent Z R z) : Z * R = 1 + z • R := by
  have he := h.right
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, sub_eq_iff_eq_add] at he
  exact he

lemma Resolvent.isUnit (h : Resolvent Z R z) : IsUnit (Z - z • 1) :=
  IsUnit.of_mul_eq_one R h.right

lemma Resolvent.covariant (h : Resolvent Z R z) (hl : Brackets Z Z) : Brackets Z R := by
  apply covariance.mpr
  intro i j
  have hc := covariance.mp (hl.sub (Brackets.one.smul z)) i j
  show diagonalSite Z i j * R = R * diagonalSite Z i j
  apply h.isUnit.mul_right_cancel
  rw [Matrix.mul_assoc, h.left, Matrix.mul_one, Matrix.mul_assoc, hc.eq, ← Matrix.mul_assoc,
    h.left, Matrix.one_mul]

lemma trace_cycle (h : Brackets Z Y) : trace (Z * Y) = trace (Y * Z) := by
  apply sub_eq_zero.mp
  simp only [trace, diag_apply, Matrix.mul_apply]
  rw [Finset.sum_comm (f := fun i j => Y i j * Z j i)]
  rw [← sum_sub_distrib]
  have hx (i : Fin d) :
      (∑ j, Z i j * Y j i) - (∑ j, Y j i * Z i j) = ∑ j, (Y j j - Y i i) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [h i j j i, ite_eq_left rfl, ite_eq_left rfl]
  simp_rw [hx]
  simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, ← sum_nsmul, sub_self]

lemma Resolvent.trace_mul (h : Resolvent Z R z) :
    trace (R * Z) = (d:ℂ) • (1 : Matrix ι ι ℂ) + z • trace R := by
  rw [h.left', trace_add, trace_smul, trace_one, Fintype.card_fin, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, Matrix.mul_one]

lemma Pair.trace_relative (p : Pair Z Y α δ y) (h : Resolvent Z R z) :
    z • trace (R * Y) = δ • trace R - y • 1 := by
  have he := congrArg (fun X => trace (R * X)) p.anti
  have hc : Brackets Z (R * Y) := (h.covariant p.linear).mul p.spin
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, trace_add, ← Matrix.mul_assoc R Y,
    ← trace_cycle hc, ← Matrix.mul_assoc R Z, ← Matrix.mul_assoc Z R, h.left', h.right',
    Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, trace_add, trace_smul, trace_smul,
    p.diag] at he
  linear_combination (norm := module) (1/2:ℂ) • he

end Kpz.Profile.Scatter.Ward
