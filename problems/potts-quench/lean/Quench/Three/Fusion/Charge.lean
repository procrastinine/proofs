module

public import Quench.Three.Fusion.Plane

/-!
# Resolving the auxiliary space at the large imaginary angle

At infinity the two weights have sum −1 and product 1/3. At these
weights each nonzero block is one of two complementary projections,
determined by the orientation of the colour change.
-/

@[expose] public section
noncomputable section

open Finset Matrix
namespace Quench.Potts.Three

variable {K : Type*} [Field K] [CharZero K] {u r : K} {n : ℕ}

/-- The first projection at limiting weights, with r the second weight. -/
def clockwise (r : K) : Matrix Plane Plane K :=
  !![-r, 1+2*r; -1-2*r, 1+r]

def counter (r : K) : Matrix Plane Plane K := 1 - clockwise r

omit [CharZero K] in
theorem clockwise_trace (r : K) : (clockwise r).trace = 1 := by
  norm_num [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, clockwise]

omit [CharZero K] in
theorem counter_trace (r : K) : (counter r).trace = 1 := by
  rw [counter, trace_sub, clockwise_trace]
  norm_num

omit [CharZero K] in
theorem clockwise_idem (h : 3*r^2 + 3*r + 1 = 0) :
    clockwise r * clockwise r = clockwise r := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [clockwise, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals first | ring1 | linear_combination -h

set_option maxHeartbeats 2400000 in
theorem block_end (h : 3*r^2 + 3*r + 1 = 0) (a b : Colour) :
    block (-1-r) r a b =
      (if a+1 = b then (1 : K) else 0) • clockwise r +
      (if a+2 = b then (1 : K) else 0) • counter r := by
  ext i j
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, counter, Matrix.sub_apply,
      Matrix.one_apply] <;>
    norm_num [clockwise, block, g, dual] <;>
    first | ring1 | linear_combination h | linear_combination -h |
      linear_combination 2*h | linear_combination -2*h

omit [CharZero K] in
theorem separate (h : 3*r^2 + 3*r + 1 = 0) (p q : Fin n → K) :
    ringProduct (fun i => p i • clockwise r + q i • counter r) =
      (∏ i, p i) • clockwise r + (∏ i, q i) • counter r := by
  have hp := clockwise_idem h
  have hq : counter r * counter r = counter r := by
    rw [counter, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hp,
      sub_self, sub_zero]
  have hpq : clockwise r * counter r = 0 := by
    rw [counter, Matrix.mul_sub, Matrix.mul_one, hp, sub_self]
  have hqp : counter r * clockwise r = 0 := by
    rw [counter, Matrix.sub_mul, Matrix.one_mul, hp, sub_self]
  induction n with
  | zero => simp [ringProduct, counter]
  | succ n ih =>
    rw [ringProduct_succ, ih, Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      hp, hq, hpq, hqp, smul_zero, zero_add, add_zero, smul_smul]
    rw [mul_comm (p 0), mul_comm (q 0)]

/-- The permutation matrix increasing every physical colour by d. -/
def colourShift (n : ℕ) (d : Colour) : Matrix (Fin n → Colour) (Fin n → Colour) K :=
  Matrix.of fun a b => if (fun i => b i + d) = a then 1 else 0

omit [CharZero K] in
theorem colourShift_zero : colourShift (K := K) n 0 = 1 := by
  ext a b
  simp [colourShift, Matrix.one_apply, eq_comm]

omit [CharZero K] in
theorem colourShift_mul (d e : Colour) :
    colourShift (K := K) n d * colourShift n e = colourShift n (e+d) := by
  ext a b
  simp [colourShift, Matrix.mul_apply, mul_ite, add_assoc]

omit [CharZero K] in
theorem colourShift_sq :
    colourShift (K := K) n 1 ^ 2 = colourShift n 2 := by
  rw [sq, colourShift_mul]
  rfl

omit [CharZero K] in
theorem colourShift_cube :
    colourShift (K := K) n 1 ^ 3 = 1 := by
  rw [pow_succ, colourShift_sq, colourShift_mul, show (1 + 2 : Colour) = 0 from rfl,
    colourShift_zero]

omit [CharZero K] in
theorem colourShift_transpose (d : Colour) :
    (colourShift (K := K) n d)ᵀ = colourShift n (-d) := by
  ext a b
  simp only [Matrix.transpose_apply, colourShift, Matrix.of_apply]
  congr 1
  exact propext (by
    simp only [funext_iff, ← sub_eq_add_neg, eq_sub_iff_add_eq, eq_comm])

/-- At the limiting weights only globally consistent orientations survive.
The physical matrix is the sum of the two nontrivial global colour shifts. -/
theorem remainder_end (hn : 0 < n) (hu : u+r = -1) (h : 3*r^2 + 3*r + 1 = 0) :
    remainder Colour n u r = colourShift n 1 + colourShift n 2 := by
  rw [show u = -1-r from eq_sub_of_add_eq hu]
  have hi : -1-r + r = -3 * (-1-r) * r := by linear_combination -h
  ext a b
  rw [block_trace hn hi]
  simp only [block_end h, separate h, trace_add, trace_smul, smul_eq_mul, clockwise_trace,
    counter_trace, mul_one]
  rw [prod_eq_indicator (fun i => a i + 1) b, prod_eq_indicator (fun i => a i + 2) b]
  change (colourShift (K := K) n 1)ᵀ a b + (colourShift (K := K) n 2)ᵀ a b = _
  rw [colourShift_transpose, colourShift_transpose, show (-1 : Colour) = 2 from rfl,
    show (-2 : Colour) = 1 from rfl, add_comm]
  rfl

end Quench.Potts.Three
end
