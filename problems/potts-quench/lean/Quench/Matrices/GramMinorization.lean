module

public import Quench.Matrices.GramBoundary

/-!
# A spectral gap from comparison with a rank-one kernel

Suppose that every entry lies between the corresponding entry of a
nonnegative rank-one kernel and R times that entry. Vectors orthogonal
to its defining vector have Rayleigh quotient at most 1 − 1/R times
the largest eigenvalue. Every two-dimensional subspace meets this
hyperplane. The argument allows zero rows in the original matrix.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Heat

open Matrix

variable {X : Type*} [Fintype X] [DecidableEq X] {A : Matrix X X ℝ} {R : ℝ}

structure Minorization (A : Matrix X X ℝ) (R : ℝ) where
  vector : X → ℝ
  nonnegative : ∀ i, 0 ≤ vector i
  nonzero : vector ≠ 0
  factor : 1 ≤ R
  lower : ∀ i j, vector i * vector j ≤ A i j
  upper : ∀ i j, A i j ≤ R * (vector i * vector j)

namespace Minorization

variable (D : Minorization A R)

omit [DecidableEq X] in
theorem trace_lower : D.vector ⬝ᵥ D.vector ≤ trace A :=
  sum_le_sum fun i _ => D.lower i i

omit [DecidableEq X] in
theorem trace_upper : trace A ≤ R * (D.vector ⬝ᵥ D.vector) := by
  rw [dotProduct, Finset.mul_sum]
  exact sum_le_sum fun i _ => D.upper i i

include D in
omit [DecidableEq X] in
theorem trace_positive : 0 < trace A := (norm_pos D.nonzero).trans_le D.trace_lower

include D in
theorem peak [Nonempty X] (h : Gram A) : Nonempty (Peak A) :=
  Peak.exists_of_power h (n := 1) zero_lt_one (by rw [pow_one]; exact D.trace_positive)

theorem weight_le (P : Peak A) : D.vector ⬝ᵥ D.vector ≤ P.high := by
  apply (mul_le_mul_iff_left₀ (norm_pos D.nonzero)).mp
  refine le_trans ?_ (P.rayleigh D.vector)
  have he (i : X) : D.vector i * (D.vector ⬝ᵥ D.vector) ≤ (A *ᵥ D.vector) i := by
    rw [dotProduct, Finset.mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (D.lower i j) (D.nonnegative j)
  conv_lhs => lhs; rw [dotProduct]
  rw [Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (he i) (D.nonnegative i)

include D in
theorem tail_one (P : Peak A) : P.excess 1 ≤ R-1 := by
  have he := D.trace_upper.trans (mul_le_mul_of_nonneg_left (D.weight_le P)
    (zero_le_one.trans D.factor))
  conv_lhs at he => rw [← pow_one A, P.original, pow_one, P.partition]
  rw [mul_comm R, mul_le_mul_iff_right₀ P.high_pos] at he
  linarith

omit [Fintype X] [DecidableEq X] in
theorem kernel_remainder (i j : X) :
    A i j - D.vector i * D.vector j ≤ (1-R⁻¹) * A i j := by
  have hr := zero_lt_one.trans_le D.factor
  have h := (inv_mul_le_iff₀ hr).mpr (D.upper i j)
  linarith

theorem orthogonal_bound (P : Peak A) {y : X → ℝ} (hy : D.vector ⬝ᵥ y = 0) :
    y ⬝ᵥ (A *ᵥ y) ≤ (1-R⁻¹) * P.high * (y ⬝ᵥ y) := by
  let z : X → ℝ := fun i => |y i|
  let B := A - vecMulVec D.vector D.vector
  have hB (i j : X) : 0 ≤ B i j := sub_nonneg.mpr (D.lower i j)
  have he : B *ᵥ y = A *ᵥ y := by
    rw [show B = _ from rfl, Matrix.sub_mulVec, Matrix.vecMulVec_mulVec, hy]
    simp
  have hz : z ⬝ᵥ z = y ⬝ᵥ y := by
    refine sum_congr rfl fun i _ => ?_
    exact abs_mul_abs_self _
  have hr : 0 ≤ 1-R⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ D.factor)
  rw [← he, ← hz, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (P.rayleigh z) hr)
  rw [dotProduct, dotProduct, Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (hB i j), mul_left_comm (1-R⁻¹), ← mul_assoc (1-R⁻¹)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (D.kernel_remainder i j) (abs_nonneg _)) (abs_nonneg _)

theorem principal_ne (P : Peak A) : D.vector ⬝ᵥ P.vector P.index ≠ 0 := by
  intro h
  have he := D.orthogonal_bound P h
  simp only [Peak.vector, P.gram.eigen, dotProduct_smul, smul_eq_mul, P.gram.norm, mul_one] at he
  have hf : 0 < R⁻¹ * P.high :=
    mul_pos (inv_pos.mpr (zero_lt_one.trans_le D.factor)) P.high_pos
  change P.high ≤ _ at he
  linarith

include D in
theorem gap (P : Peak A) (i : X) (hi : i ≠ P.index) : P.ratio i ≤ 1-R⁻¹ := by
  let a := D.vector ⬝ᵥ P.vector P.index
  let b := -(D.vector ⬝ᵥ P.vector i)
  let y := a • P.vector i + b • P.vector P.index
  have hy : D.vector ⬝ᵥ y = 0 := by
    simp only [y, dotProduct_add, dotProduct_smul, smul_eq_mul, a, b]
    ring
  have hn : y ⬝ᵥ y = a^2+b^2 := by
    simp only [y, Peak.vector, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      P.gram.orthogonal, hi, Ne.symm hi, ite_true, ite_false, smul_eq_mul]
    ring
  have hq : P.gram.root i * (y ⬝ᵥ y) ≤ y ⬝ᵥ (A *ᵥ y) := by
    rw [hn]
    simp only [y, Peak.vector, Matrix.mulVec_add, Matrix.mulVec_smul, P.gram.eigen,
      add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, P.gram.orthogonal,
      hi, Ne.symm hi, ite_true, ite_false, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_right (P.largest i) (sq_nonneg b)]
  have hp : 0 < y ⬝ᵥ y := by
    rw [hn]
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (D.principal_ne P)) (sq_nonneg _)
  exact (div_le_iff₀ P.high_pos).mpr
    ((mul_le_mul_iff_left₀ hp).mp (hq.trans (D.orthogonal_bound P hy)))

include D in
theorem tail (P : Peak A) (k : ℕ) : P.excess (k+1) ≤ (1-R⁻¹)^k * (R-1) :=
  (P.geometric _ (D.gap P) k).trans (mul_le_mul_of_nonneg_left (D.tail_one P)
    (pow_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ D.factor)) _))

end Minorization

theorem Peak.partitions (P : Peak A) {n : ℕ} {s : ℝ} (h : P.excess n ≤ s) :
    trace (A^n)^2 ≤ (1+s)^2 * trace (A^(2*n)) := by
  rw [P.original n, P.original (2*n), Nat.mul_comm 2 n, pow_mul P.high, mul_pow,
    mul_left_comm ((1+s)^2)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  refine le_trans ?_ (le_mul_of_one_le_right (sq_nonneg _) (P.trace_lower _))
  refine pow_le_pow_left₀ (P.trace_pos _).le ?_ 2
  rw [P.partition]
  exact add_le_add_right h _

end Quench.Heat
