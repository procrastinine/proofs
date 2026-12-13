module

public import Quench.Potts.RingEnergy

/-!
# Successive lengths of a periodic Potts chain

A Gram factor of the spatial transfer also compares three neighbouring
lengths. This gives log convexity of the finite-temperature partition
function and concavity of the ground energy for every finite colour set.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench

open Matrix

namespace Heat

variable {I J : Type*} [Fintype I] [Fintype J]

theorem trace_square (A B : Matrix I J ℝ) :
    trace (A * Bᵀ) ^ 2 ≤ trace (A * Aᵀ) * trace (B * Bᵀ) := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun p : I × J => A p.1 p.2)
    (fun p : I × J => B p.1 p.2)
  simpa only [Fintype.sum_prod_type, sq, Matrix.trace, diag_apply,
    Matrix.mul_apply, transpose_apply] using h

theorem Gram.log_convex [DecidableEq I] {A : Matrix I I ℝ} (h : Gram A) (n : ℕ) :
    trace (A ^ (n+1)) ^ 2 ≤ trace (A ^ n) * trace (A ^ (n+2)) := by
  obtain ⟨_,_,U,hU⟩ := h.pow n
  have hs := trace_square U (A * U)
  rw [transpose_mul, h.symmetric, ← Matrix.mul_assoc, ← hU,
    ← Matrix.mul_assoc, Matrix.mul_assoc A U, ← hU, ← pow_succ', ← pow_succ, ← pow_succ] at hs
  exact hs

end Heat

namespace Potts

open Filter Topology
variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {N : ℕ}

omit [Nonempty C] in
theorem rectangle_log_convex (hN : 0 < N) {n : ℕ} (hn : 0 < n)
    {d : ℝ} (hd : 0 ≤ d) :
    trace (rectangle (C := C) (finRotate (N+1)) d ^ n) ^ 2 ≤
      trace (rectangle (C := C) (finRotate N) d ^ n) *
      trace (rectangle (C := C) (finRotate (N+2)) d ^ n) := by
  rw [← ringProduct_const n, ← ringProduct_const n, ← ringProduct_const n,
    rectangle_turn (Nat.succ_pos _) hn (fun _ => hd), rectangle_turn hN hn (fun _ => hd),
    rectangle_turn (Nat.succ_pos _) hn (fun _ => hd)]
  exact (column_gram (fun _ => hd)).log_convex N

theorem heat_log_convex (hN : 0 < N) {t : ℝ} (ht : 0 ≤ t) :
    trace (rawHeat (C := C) (finRotate (N+1)) t) ^ 2 ≤
      trace (rawHeat (C := C) (finRotate N) t) *
      trace (rawHeat (C := C) (finRotate (N+2)) t) := by
  have h (k : ℕ) := Heat.trace_limit (rectangle_limit (C := C) (finRotate k) t)
  refine le_of_tendsto_of_tendsto ((h (N+1)).pow 2) ((h N).mul (h (N+2))) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact rectangle_log_convex hN hn (div_nonneg ht (Nat.cast_nonneg n))

namespace Vacuum

theorem energy_concave (hN : 0 < N) (X : Vacuum (finRotate N) C)
    (Y : Vacuum (finRotate (N+1)) C) (Z : Vacuum (finRotate (N+2)) C) :
    X.energy + Z.energy ≤ 2 * Y.energy := by
  let d (k : ℕ) := (Fintype.card (Fin k → C) : ℝ)
  have hd (k : ℕ) : 0 < d k := by unfold d; exact_mod_cast Fintype.card_pos
  let a := 2 * Y.value (G (finRotate (N+1)))
  let b := X.value (G (finRotate N)) + Z.value (G (finRotate (N+2)))
  have hbound (t : ℝ) (ht : 0 ≤ t) :
      Real.exp (t * a) ≤ (d N * d (N+2)) * Real.exp (t * b) := by
    have h := (pow_le_pow_left₀ (Real.exp_pos _).le (Y.trace_lower t) 2).trans
      ((heat_log_convex hN ht).trans
        (mul_le_mul (X.trace_upper ht) (Z.trace_upper ht) (Z.trace_positive _).le
          ((X.trace_positive _).le.trans (X.trace_upper ht))))
    unfold a b
    rw [mul_left_comm, two_mul, Real.exp_add, mul_add, Real.exp_add, ← sq]
    exact h.trans_eq (mul_mul_mul_comm _ _ _ _)
  have hrate := exp_rate (mul_pos (hd N) (hd (N+2))) hbound
  dsimp only [a,b] at hrate
  simp only [energy, Fintype.card_fin, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  linarith

end Vacuum
end Potts

end Quench
