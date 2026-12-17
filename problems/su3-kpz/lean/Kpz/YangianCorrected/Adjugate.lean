import Kpz.YangianCorrected.CoefficientCompatibility

/-!
# The shifted adjugate of the fundamental intertwiner

The entries of a two-by-two block need not commute. Its linear adjugate
still reverses multiplication by the auxiliary spin. When the block
is invariant the resulting correction is exactly the spectral shift.
-/

noncomputable section
namespace Kpz.Yangian.Corrected
namespace Fundamental

open Axis Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A : Type*} [Ring A]

variable {q j : Triple A} {X Y : Block A}

theorem scalar_zero : scalar (0:A) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem scalar_one : scalar (1:A) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem scalar_add (x y : A) : scalar (x+y) = scalar x + scalar y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scalar]

theorem tr_add (X Y : Block A) : tr (X+Y) = tr X + tr Y := by
  simp only [tr,Matrix.add_apply]
  abel

theorem tr_zero : tr (0 : Block A) = 0 := by simp [tr]

theorem sharp_add (X Y : Block A) : sharp (X+Y) = sharp X + sharp Y := by
  simp only [sharp,tr_add,scalar_add]
  abel

theorem sharp_sub (X Y : Block A) : sharp (X-Y) = sharp X - sharp Y := by
  rw [eq_sub_iff_add_eq,← sharp_add,sub_add_cancel]

theorem sharp_zero : sharp (0:Block A) = 0 := by rw [sharp,tr_zero,scalar_zero,sub_zero]

theorem sharp_scalar (x : A) : sharp (scalar x) = scalar x := by
  rw [sharp,trace_scalar,two_mul,scalar_add,add_sub_cancel_right]

theorem sharp_one : sharp (1:Block A) = 1 := by rw [← scalar_one,sharp_scalar]

theorem sharp_left (x : A) (X : Block A) : sharp (scalar x * X) = scalar x * sharp X := by
  ext i j
  rw [scalar_mul,sharp_apply,sharp_apply]
  fin_cases i <;> fin_cases j <;> simp [scalar_mul]

theorem sharp_right (x : A) (X : Block A) : sharp (X * scalar x) = sharp X * scalar x := by
  ext i j
  rw [mul_scalar,sharp_apply,sharp_apply]
  fin_cases i <;> fin_cases j <;> simp [mul_scalar]

theorem sharp_T_left (i : Axis) (X : Block A) : sharp (T i * X) = -(sharp X * T i) := by
  ext a b
  simp only [sharp_apply,Matrix.neg_apply,Matrix.mul_apply,Fin.sum_univ_two]
  cases i <;> fin_cases a <;> fin_cases b <;> simp [T]

theorem sharp_T_right (i : Axis) (X : Block A) : sharp (X * T i) = -(T i * sharp X) := by
  ext a b
  simp only [sharp_apply,Matrix.neg_apply,Matrix.mul_apply,Fin.sum_univ_two]
  cases i <;> fin_cases a <;> fin_cases b <;> simp [T]

theorem sharp_lie (i : Axis) (X : Block A) : sharp ⁅T (A:=A) i,X⁆ = ⁅T (A:=A) i,sharp X⁆ := by
  rw [Ring.lie_def,sharp_sub,sharp_T_left,sharp_T_right,Ring.lie_def]
  abel

theorem Invariant.sharp (hx : Invariant q X) : Invariant q (Fundamental.sharp X) := by
  have ht (i) := tr_total q X i
  have hq (i) : ⁅q i,tr X⁆ = 0 := by rw [← ht,hx i,tr_zero]
  intro i
  rw [Fundamental.sharp,lie_sub,invariant_scalar hq _,hx i,sub_zero]

theorem sharp_sym (hx : Invariant q X) (b c : Axis) :
    sharp ((T b * lift q c) * X + X * (T b * lift q c)) =
    -((T b * lift q c) * sharp X + sharp X * (T b * lift q c)) -
      ⁅T (A:=A) b,⁅T (A:=A) c,sharp X⁆⁆ := by
  have hq := hx.sharp c
  simp only [total,Pi.add_apply,add_lie] at hq
  rw [sharp_add,mul_assoc,← mul_assoc X,sharp_T_left,lift,sharp_right,sharp_left,sharp_T_right]
  change -((lift q c * sharp X) * T b) + -(T b * sharp X) * lift q c = _
  linear_combination (norm := (simp only [Ring.lie_def,lift]; noncomm_ring))
    T b * hq - hq * T b + sharp X * separate q b c

theorem sharp_twist (hx : Invariant q X) (i : Axis) :
    sharp (twist T (lift q) i * X + X * twist T (lift q) i) =
      -(twist T (lift q) i * sharp X + sharp X * twist T (lift q) i) -
      2 * ⁅T (A:=A) i,sharp X⁆ := by
  have hsub (b c) :
      sharp ((T b * lift q c - T c * lift q b) * X + X * (T b * lift q c - T c * lift q b)) =
        -((T b * lift q c - T c * lift q b) * sharp X +
          sharp X * (T b * lift q c - T c * lift q b)) -
        ⁅⁅T (A:=A) b,T (A:=A) c⁆,sharp X⁆ := by
    rw [sub_mul,mul_sub,sub_add_sub_comm,sharp_sub,sharp_sym hx,sharp_sym hx,
      lie_lie,sub_mul,mul_sub]
    abel
  cases i with
  | e => rw [twist,hsub,spin.he,two_mul (T e),add_lie,two_mul]
  | f => rw [twist,hsub,spin.fh,two_mul (T f),add_lie,two_mul]
  | h =>
    rw [twist,two_mul,add_mul,mul_add,add_add_add_comm,sharp_add,hsub,spin.ef,add_mul,mul_add,
      two_mul]
    abel

theorem sharp_opposite (hx : Invariant q X) (j : Triple A) (i : Axis) :
    sharp (plus q j i * X - X * minus q j i) + 2 * ⁅T (A:=A) i,sharp X⁆ =
      minus q j i * sharp X - sharp X * plus q j i := by
  have hr : plus q j i * X - X * minus q j i =
      scalar (j i) * X - X * scalar (j i) + (twist T (lift q) i * X + X * twist T (lift q) i) := by
    simp only [plus,minus,Pi.add_apply,Pi.sub_apply,lift]
    noncomm_ring
  rw [hr,sharp_add,sharp_sub,sharp_left,sharp_right,sharp_twist hx]
  simp only [plus,minus,Pi.add_apply,Pi.sub_apply,lift]
  noncomm_ring

end Fundamental
end Kpz.Yangian.Corrected
