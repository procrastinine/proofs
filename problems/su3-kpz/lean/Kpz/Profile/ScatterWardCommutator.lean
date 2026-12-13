import Kpz.Profile.ScatterWardResolvent

/-!
# The summed relative commutator

The trace of the commutator of each relative generator with its
opposite entry in RY is zero. Expanding the derivative of the
resolvent gives a quadratic identity among partial traces.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset

namespace Kpz.Profile.Scatter.Ward

open Recovery

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
  {Z Y R N : Tensor ι d} {α δ y z : ℂ}

lemma Pair.relative_linear (p : Pair Z Y α δ y) (i j : Fin d) :
    scalar (Fin d) (Y i j) * Z - Z * scalar (Fin d) (Y i j) =
      Y * single j i (1 : Matrix ι ι ℂ) - single j i 1 * Y := by
  ext k l : 1
  rw [Matrix.sub_apply, Matrix.sub_apply, scalar_left, scalar_right, unit_left, unit_right]
  exact p.spin.flip i j k l

lemma Pair.relative_square (p : Pair Z Y α δ y) (i j : Fin d) :
    scalar (Fin d) (Y i j) * Y - Y * scalar (Fin d) (Y i j) =
      Z * single j i (1 : Matrix ι ι ℂ) - single j i 1 * Z := by
  ext k l : 1
  rw [Matrix.sub_apply, Matrix.sub_apply, scalar_left, scalar_right, unit_left, unit_right]
  exact p.mixed i j k l

lemma Resolvent.commutator (h : Resolvent Z R z) (U : Tensor ι d) :
    U * R - R * U = -(R * (U * Z - Z * U) * R) := by
  rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc R Z, h.left',
    ← Matrix.mul_assoc R U, Matrix.mul_assoc (R * U), h.right']
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  abel

lemma Pair.variation (p : Pair Z Y α δ y) (h : Resolvent Z R z) (i j : Fin d) :
    Y i j * (R * Y) j i - (R * Y) j i * Y i j =
      -((R * Y) j j * (R * Y) i i) + R j j * (Y * R * Y) i i +
        (R * Z) j j - R j j * Z i i := by
  let E : Tensor ι d := single j i 1
  let U := scalar (Fin d) (Y i j)
  have hc : U * R - R * U = -(R * (Y * E - E * Y) * R) := by
    rw [h.commutator U, ← p.relative_linear i j]
  have hd : U * Y - Y * U = Z * E - E * Z := p.relative_square i j
  have he : U * (R * Y) - (R * Y) * U =
      -(R * Y * E * (R * Y)) + R * E * (Y * R * Y) + R * Z * E - R * E * Z := by
    calc
      _ = (U * R - R * U) * Y + R * (U * Y - Y * U) := by noncomm_ring
      _ = _ := by rw [hc, hd]; noncomm_ring
  have hh := congrArg (fun M : Tensor ι d => M j i) he
  simpa only [U, E, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, scalar_left,
    scalar_right, unit_middle, unit_right, ite_true] using hh

lemma Pair.sum_commutator (p : Pair Z Y α δ y) (h : Resolvent Z R z) :
    (∑ i, ∑ j, (Y i j * (R * Y) j i - (R * Y) j i * Y i j)) =
      -(trace (R*Y) * trace (R*Y)) + trace R * trace (Y * R * Y) +
        (d:ℂ) • trace (R * Z) - trace R * trace Z := by
  rw [sum_comm]
  simp only [p.variation h, sum_sub_distrib, sum_add_distrib, sum_neg_distrib, ← Matrix.mul_sum,
    ← Matrix.sum_mul, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
    ← Finset.smul_sum, trace, diag_apply]

lemma Pair.trace_commutator (p : Pair Z Y α δ y) (h : Resolvent Z R z) :
    trace (-(trace (R*Y) * trace (R*Y)) + trace R * trace (Y * R * Y) +
        (d:ℂ) • trace (R * Z) - trace R * trace Z) = 0 := by
  rw [← p.sum_commutator h]
  simp only [trace_sum, trace_sub]
  exact sum_eq_zero fun i _ => sum_eq_zero fun j _ => sub_eq_zero.mpr (trace_mul_comm _ _)

end Kpz.Profile.Scatter.Ward
