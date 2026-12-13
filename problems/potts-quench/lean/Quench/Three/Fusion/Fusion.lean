module

public import Quench.Three.Fusion.Local

/-!
# A trace identity for a three-state row

The two fusion identities on one site determine the auxiliary trace for
a row of arbitrary length. The parameters may vary along the row.
-/

@[expose] public section
noncomputable section
open Matrix

namespace Quench.Potts.Three

variable {K : Type*} [Field K] [CharZero K]

def L : Matrix Colour Pair K :=
  !![0, -1/6, -1/2, 1/3; 0, 1/3, 0, 1/3; 0, 1/3, 0, -2/3]

def V : Matrix Pair Unit K := Matrix.of fun i _ => if i = 0 then 1 else 0

theorem split : P (K := K) * L (K := K) + V (K := K) * W (K := K) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_four,
      Matrix.one_apply, P, L, V, W, Matrix.vecHead, Matrix.vecTail]

theorem left : L (K := K) * P (K := K) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply, L, P]

theorem right : W (K := K) * V (K := K) = 1 := by
  ext i j
  cases i
  cases j
  norm_num [Matrix.mul_apply, Fin.sum_univ_four, W, V]

structure Cell (K : Type*) where
  angle : K
  incoming : Colour
  outgoing : Colour

def tensorRow (w : List (Cell K)) : Matrix Pair Pair K :=
  (w.map (fun x => D x.angle x.incoming x.outgoing)).prod

def shiftedRow (w : List (Cell K)) : Matrix Colour Colour K :=
  (w.map (fun x => R x.angle x.incoming x.outgoing)).prod

def scalar (w : List (Cell K)) : K :=
  (w.map (fun x => denom x.angle * (entry x.incoming x.outgoing : K))).prod

theorem on_plane (w : List (Cell K)) :
    tensorRow w * (P (K := K)) =
      (-1 : K)^w.length • (P (K := K) * shiftedRow w) := by
  induction w with
  | nil => simp [tensorRow, shiftedRow]
  | cons x w ih =>
    rw [show tensorRow (x::w) = D x.angle x.incoming x.outgoing * tensorRow w by
          simp [tensorRow],
        show shiftedRow (x::w) = R x.angle x.incoming x.outgoing * shiftedRow w by
          simp [shiftedRow], List.length_cons, pow_succ,
        Matrix.mul_assoc, ih, Matrix.mul_smul, ← Matrix.mul_assoc, intertwine,
        Matrix.neg_mul, Matrix.mul_assoc, mul_neg_one, neg_smul, smul_neg]

theorem on_line (w : List (Cell K)) :
    W (K := K) * tensorRow w = scalar w • (W (K := K)) := by
  induction w with
  | nil => simp [tensorRow,scalar]
  | cons x w ih =>
    rw [show tensorRow (x::w) = D x.angle x.incoming x.outgoing * tensorRow w by
          simp [tensorRow],
        ← Matrix.mul_assoc, quotient, Matrix.smul_mul, ih, smul_smul]
    simp [scalar]

/-- The two shifted transfers and the one-dimensional quotient account
for the entire tensor transfer. This holds even at the roots of the
common denominator. -/
theorem fused_trace (w : List (Cell K)) :
    (tensorRow w).trace =
      (-1 : K)^w.length * (shiftedRow w).trace + scalar w := by
  calc
    _ = (tensorRow w * (P (K := K) * L (K := K) +
          V (K := K) * W (K := K))).trace := by rw [split, Matrix.mul_one]
    _ = _ := by
      rw [Matrix.mul_add, trace_add, ← Matrix.mul_assoc, on_plane, Matrix.smul_mul,
        trace_smul, smul_eq_mul, Matrix.mul_assoc, trace_mul_comm (P (K := K)),
        Matrix.mul_assoc, left, Matrix.mul_one, ← Matrix.mul_assoc (tensorRow w),
        trace_mul_comm _ (W (K := K)), ← Matrix.mul_assoc, on_line, Matrix.smul_mul,
        right, trace_smul, trace_one]
      simp

theorem even_trace (w : List (Cell K)) (he : Even w.length) :
    (tensorRow w).trace = scalar w + (shiftedRow w).trace := by
  rw [fused_trace, he.neg_pow, one_pow, one_mul, add_comm]

end Quench.Potts.Three
