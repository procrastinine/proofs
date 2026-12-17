import Kpz.ThermalState.MarkInvariant

/-!
# Disjoint invariant factors do not change local pairings

For the overlap with an additive charge, an independent outside
factor has zero mean spin. In the ordered charge the cross terms
vanish for the same reason. A centered insertion also kills the
ordered charge wholly contained in an outside factor.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState.Block
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
open Kpz.Rows Kpz.Experiment
variable {N d n m : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} [NeZero d] {η : Bond d} {h : Two d} {σ : ℝ}

variable {k l : ℕ}

theorem tensor_front_back (P X : Obs d n) (Q Y : Obs d m) :
    ntr (tensor P Q * (front n m X * back n m Y)) = ntr (P*X) * ntr (Q*Y) := by
  rw [tensor_eq, split_trace (prefix_before _) (pad_after _) (prefix_before _) (pad_after _),
    ← front_mul, ← back_mul, ntr_pad (by omega), ntr_pad le_rfl]

theorem tensor_front (P X : Obs d n) (Q : Obs d m) (hQ : ntr Q = 1) :
    ntr (tensor P Q * front n m X) = ntr (P*X) := by
  have h := tensor_front_back P X Q 1
  simpa only [back, pad_identity le_rfl, Matrix.mul_one, hQ, mul_one] using h

theorem tensor_back (P : Obs d n) (Q Y : Obs d m) (hP : ntr P = 1) :
    ntr (tensor P Q * back n m Y) = ntr (Q*Y) := by
  have h := tensor_front_back P 1 Q Y
  simpa only [front, pad_identity (by omega : 0+n ≤ n+m),
    Matrix.one_mul, Matrix.mul_one, hP, one_mul] using h

theorem spin_front {P : Obs d n} {Q : Obs d m} (hq : SpinInvariant V Q)
    (hn : ntr Q = 1) (v : Fin N → ℝ) (X : Obs d n) :
    ntr (tensor P Q * (front n m X * sumSpin (V.act v) (n+m))) =
      ntr (P * (X * sumSpin (V.act v) n)) := by
  rw [split_spin, Matrix.mul_add, ← front_mul, Matrix.mul_add, ntr_add,
    tensor_front _ _ _ hn, tensor_front_back, hq.sum_act, mul_zero, add_zero]

theorem spin_back {P : Obs d n} {Q : Obs d m} (hp : SpinInvariant V P)
    (hn : ntr P = 1) (v : Fin N → ℝ) (X : Obs d m) :
    ntr (tensor P Q * (back n m X * sumSpin (V.act v) (n+m))) =
      ntr (Q * (X * sumSpin (V.act v) m)) := by
  rw [split_spin, Matrix.mul_add, ← back_mul, Matrix.mul_add, ntr_add,
    (commute_parts _ _).symm.eq, tensor_front_back, hp.sum_act, zero_mul, zero_add,
    tensor_back _ _ _ hn]

theorem ordered_front {P : Obs d n} {Q : Obs d m} (hq : SpinInvariant V Q)
    (hn : ntr Q = 1) (q : One d) {X : Obs d n} (hx : ntr (P*X) = 0) :
    ntr (tensor P Q * (front n m X * ordered V q (n+m))) =
      ntr (P * (X * ordered V q n)) := by
  rw [split_ordered, Matrix.mul_add, Matrix.mul_add (front n m X), ← front_mul, Matrix.mul_add,
    Matrix.mul_add (tensor P Q), ntr_add, ntr_add, tensor_front _ _ _ hn,
    tensor_front_back P X, hx, zero_mul, add_zero]
  rw [Matrix.mul_smul, Matrix.mul_smul, ntr_smul, Finset.mul_sum, Finset.mul_sum, ntr_sum]
  suffices hz : ∀ a : Fin N, ntr (tensor P Q * (front n m X *
      tensor (sumSpin (adM (V.T a) q) n) (sumSpin (V.T a) m))) = 0 by
    simp only [hz, sum_const_zero, mul_zero, add_zero]
  intro a
  rw [tensor_eq (sumSpin _ _), ← Matrix.mul_assoc (front _ _ X),
    ← front_mul, tensor_front_back, hq.sum_basis, mul_zero]

theorem ordered_back {P : Obs d n} {Q : Obs d m} (hp : SpinInvariant V P)
    (hn : ntr P = 1) (q : One d) {X : Obs d m} (hx : ntr (Q*X) = 0) :
    ntr (tensor P Q * (back n m X * ordered V q (n+m))) =
      ntr (Q * (X * ordered V q m)) := by
  rw [split_ordered, Matrix.mul_add, Matrix.mul_add (back n m X), ← back_mul, Matrix.mul_add,
    Matrix.mul_add (tensor P Q), ntr_add, ntr_add, tensor_back _ _ _ hn,
    (commute_parts _ _).symm.eq, tensor_front_back, hx, mul_zero, zero_add]
  rw [Matrix.mul_smul, Matrix.mul_smul, ntr_smul, Finset.mul_sum, Finset.mul_sum, ntr_sum]
  suffices hz : ∀ a : Fin N, ntr (tensor P Q * (back n m X *
      tensor (sumSpin (adM (V.T a) q) n) (sumSpin (V.T a) m))) = 0 by
    simp only [hz, sum_const_zero, mul_zero, add_zero]
  intro a
  rw [tensor_eq (sumSpin _ _), ← Matrix.mul_assoc (back _ _ X),
    (commute_parts _ _).symm.eq, Matrix.mul_assoc (front _ _ _), ← back_mul,
    tensor_front_back, hp.sum_ad, zero_mul]

end Kpz.ThermalState.Block
