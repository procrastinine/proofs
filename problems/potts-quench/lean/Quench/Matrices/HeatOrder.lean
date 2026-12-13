module

public import Quench.Matrices.HeatEigen

/-!
# An entrywise lower bound on positive heat kernels

For a matrix with nonnegative entries the constant and linear terms
of its heat exponential bound each entry from below. This follows
directly from the finite-product construction.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Heat

open Matrix Filter Topology NormedSpace
variable {X : Type*} [Fintype X] [DecidableEq X]
  {A : Matrix X X ℝ}

theorem linear_lower (h : ∀ i j, 0 ≤ A i j) (n : ℕ) (i j : X) :
    (1 + (n : ℝ) • A) i j ≤ ((1 + A) ^ n) i j := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    have h1 (x y : X) : 0 ≤ (1 + A) x y := by
      rw [Matrix.add_apply, Matrix.one_apply]
      split <;> linarith [h x y]
    have hp : 0 ≤ (A * A) i j := sum_nonneg fun k _ => mul_nonneg (h _ _) (h _ _)
    rw [pow_succ]
    suffices (1 + (↑(n+1) : ℝ) • A) i j ≤ ((1 + (n : ℝ) • A) * (1+A)) i j from
      this.trans (sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right (ih k) (h1 k j)))
    rw [Matrix.add_mul, one_mul, Matrix.mul_add, mul_one, Matrix.smul_mul]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]
    linarith [mul_nonneg (Nat.cast_nonneg n) hp]

variable [Nonempty X]

theorem exp_lower (h : ∀ i j, 0 ≤ A i j) {t : ℝ} (ht : 0 ≤ t) (i j : X) :
    (1 + t • A) i j ≤ exp (t • A) i j := by
  have hd (a b : X) : HasDerivAt (fun u : ℝ => ((1 : Matrix X X ℝ) + u • A) a b)
      (A a b) 0 := by
    simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_mul] using
      (((hasDerivAt_id' (0 : ℝ)).mul_const (A a b)).const_add ((1 : Matrix X X ℝ) a b))
  have he := matrix_limit (g := A) (f := fun u : ℝ => 1 + u • A) (by simp) hd t
  refine ge_of_tendsto (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp he i) j) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hh : ∀ a b, 0 ≤ ((t / n) • A) a b :=
    fun a b => mul_nonneg (by positivity) (h a b)
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simpa only [smul_smul, mul_div_cancel₀ t hn'] using linear_lower hh n i j

theorem exp_nonneg (h : ∀ i j, 0 ≤ A i j) {t : ℝ} (ht : 0 ≤ t) (i j : X) :
    0 ≤ exp (t • A) i j := by
  apply le_trans _ (exp_lower h ht i j)
  rw [Matrix.add_apply, Matrix.one_apply]
  apply add_nonneg
  · split <;> simp
  · exact mul_nonneg ht (h i j)

theorem exp_diagonal (h : ∀ i j, 0 ≤ A i j) {t : ℝ} (ht : 0 ≤ t) (i : X) :
    1 ≤ exp (t • A) i i := by
  apply le_trans _ (exp_lower h ht i i)
  rw [Matrix.add_apply, Matrix.one_apply_eq]
  exact le_add_of_nonneg_right (mul_nonneg ht (h i i))

omit [DecidableEq X] in
theorem trace_pair_pos {B : Matrix X X ℝ}
    (ha : ∀ i j, 0 ≤ A i j) (hb : ∀ i j, 0 ≤ B i j)
    (h₁ : ∀ i, 0 < A i i) (h₂ : ∀ i, 0 < B i i) :
    0 < trace (A * B) := by
  refine sum_pos (fun i _ => ?_) univ_nonempty
  rw [Matrix.diag_apply, Matrix.mul_apply]
  exact sum_pos' (fun j _ => mul_nonneg (ha i j) (hb j i))
    ⟨i, mem_univ _, mul_pos (h₁ i) (h₂ i)⟩

end Quench.Heat
