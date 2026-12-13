import Kpz.Profile.ScatterWardCommutator

/-!
# An exact second-moment identity for the partial resolvent

Using the two scalar-square relations in the summed commutator
eliminates all relative generators. Only the partial resolvents
at opposite arguments remain. The formula is polynomial in the
spectral parameter, so the algebra does not require division by it.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix

namespace Kpz.Profile.Scatter.Ward

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
  {Z Y R N : Tensor ι d} {α δ y z : ℂ}

lemma resolvent_sub (h : Resolvent Z R z) (g : Resolvent Z N (-z)) :
    (2*z) • (N * R) = R - N := by
  have he := Matrix.mul_assoc N Z R
  rw [g.left', h.right', Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul] at he
  linear_combination (norm := module) -he

lemma Pair.relative_swap (p : Pair Z Y α δ y) (h : Resolvent Z R z)
    (g : Resolvent Z N (-z)) :
    Y * R = -(N * Y) + (2*δ) • (N * R) := by
  have he := congrArg (fun A => N * A * R) p.anti
  rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc N Z,
    ← Matrix.mul_assoc N Y Z, Matrix.mul_assoc (N * Y), g.left', h.right'] at he
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_assoc] at he ⊢
  linear_combination (norm := module) he

lemma Pair.relative_triple (p : Pair Z Y α δ y) (h : Resolvent Z R z)
    (g : Resolvent Z N (-z)) :
    z • (Y * R * Y) = (z * (z^2-α)) • N + z • Z - z^2 • 1 + δ • (R * Y - N * Y) := by
  have ht : N * (Z*Z) = Z - z • 1 + z^2 • N := by
    rw [← Matrix.mul_assoc, g.left', Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, g.left']
    module
  have hr := congrArg (fun A : Tensor ι d => A * Y) (resolvent_sub h g)
  rw [Matrix.smul_mul, Matrix.sub_mul] at hr
  rw [p.relative_swap h g, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc N Y,
    p.square, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ht, Matrix.smul_mul]
  linear_combination (norm := module) δ • hr

lemma Pair.trace_triple (p : Pair Z Y α δ y) (h : Resolvent Z R z)
    (g : Resolvent Z N (-z)) :
    z^2 • trace (Y * R * Y) =
      (z^2 * (z^2-α)) • trace N + z^2 • trace Z - (z^3*d) • 1 +
        δ • (δ • trace R + δ • trace N - (2*y) • 1) := by
  have he := congrArg trace (p.relative_triple h g)
  simp only [trace_smul, trace_add, trace_sub, trace_one, Fintype.card_fin] at he
  rw [show (d : Matrix ι ι ℂ) = (d:ℂ) • 1 by
    rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, Matrix.mul_one]] at he
  linear_combination (norm := module) z • he + δ • (p.trace_relative h) + δ • (p.trace_relative g)

set_option maxHeartbeats 500000 in
lemma Pair.eliminate (p : Pair Z Y α δ y) (h : Resolvent Z R z)
    (g : Resolvent Z N (-z)) :
    z^2 • (-(trace (R*Y) * trace (R*Y)) + trace R * trace (Y * R * Y) +
        (d:ℂ) • trace (R * Z) - trace R * trace Z) =
      (z^2*d^2-y^2) • (1 : Matrix ι ι ℂ) +
        (z^2*(z^2-α)+δ^2) • (trace R * trace N) := by
  have hn : z^2 • (trace (R*Y) * trace (R*Y)) =
      (δ • trace R - y • 1) * (δ • trace R - y • 1) := by
    rw [← p.trace_relative h, smul_mul_smul_comm, sq]
  rw [smul_sub, smul_add, smul_add, smul_neg, hn, ← Matrix.mul_smul, p.trace_triple h g,
    h.trace_mul]
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  module

theorem Pair.identity (p : Pair Z Y α δ y) (h : Resolvent Z R z)
    (g : Resolvent Z N (-z)) :
    (z^2*(z^2-α)+δ^2) * trace (trace R * trace N) =
      (y^2-z^2*d^2) * (Fintype.card ι : ℂ) := by
  have he := congrArg trace (p.eliminate h g)
  rw [trace_smul, p.trace_commutator h, smul_zero, trace_add, trace_smul, trace_one,
    trace_smul, smul_eq_mul, smul_eq_mul] at he
  linear_combination -he

end Kpz.Profile.Scatter.Ward
