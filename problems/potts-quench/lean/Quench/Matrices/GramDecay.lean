module

public import Quench.Matrices.GramSpectrum

/-!
# A trace criterion for suppression of all other eigenvalues

The ratio of the squared partition sum at length n to the partition
sum at 2n bounds the entire normalized spectral tail. Once the excess
above one is less than one, the bound improves geometrically on all
longer rings. The maximizing eigenvalue is then simple.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Heat.Peak

open Matrix

variable {X : Type*} [Fintype X] [DecidableEq X] {A : Matrix X X ℝ} (P : Peak A)

def excess (n : ℕ) := ∑ i ∈ univ.erase P.index, P.ratio i ^ n

theorem excess_nonneg (n : ℕ) : 0 ≤ P.excess n :=
  sum_nonneg fun i _ => pow_nonneg (P.ratio_nonneg i) _

theorem partition (n : ℕ) : trace (P.normalized ^ n) = 1 + P.excess n := by
  rw [P.power_trace, ← add_sum_erase _ _ (mem_univ P.index), P.ratio_high, one_pow]
  rfl

theorem excess_antitone : Antitone P.excess := by
  intro n m h
  exact sum_le_sum fun i _ => pow_le_pow_of_le_one (P.ratio_nonneg i) (P.ratio_le i) h

theorem one_tail {i : X} (h : i ≠ P.index) (n : ℕ) :
    P.ratio i ^ n ≤ P.excess n :=
  single_le_sum (f := fun i => P.ratio i ^ n)
    (fun i _ => pow_nonneg (P.ratio_nonneg i) _) (mem_erase.mpr ⟨h, mem_univ _⟩)

theorem excess_add (n m : ℕ) : P.excess (n+m) ≤ P.excess n * P.excess m := by
  unfold excess
  rw [Finset.sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [pow_add]
  exact mul_le_mul_of_nonneg_left (P.one_tail (mem_erase.mp hi).1 m)
    (pow_nonneg (P.ratio_nonneg _) n)

theorem excess_mul (n : ℕ) {k : ℕ} (hk : 0 < k) : P.excess (k*n) ≤ P.excess n ^ k := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
    rw [Nat.succ_mul, pow_succ]
    exact (P.excess_add _ _).trans (mul_le_mul_of_nonneg_right ih (P.excess_nonneg n))

theorem excess_bound {n l : ℕ} {r : ℝ} (hr : P.excess n ≤ r) (hn : 0 < n) (hl : n ≤ l) :
    P.excess l ≤ r ^ (l / n) :=
  (P.excess_antitone (Nat.div_mul_le_self l n)).trans
    ((P.excess_mul n (Nat.div_pos hl hn)).trans (pow_le_pow_left₀ (P.excess_nonneg _) hr _))

theorem criterion {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (h : trace (A^n)^2 ≤ (1+r) * trace (A^(2*n))) : P.excess n ≤ r := by
  rw [P.original n, P.original (2*n), Nat.mul_comm 2 n, pow_mul P.high, mul_pow,
    mul_left_comm (1+r)] at h
  have he := (mul_le_mul_iff_right₀ (pow_pos (pow_pos P.high_pos n) 2)).mp h
  have ht : trace (P.normalized ^ (n*2)) ≤ trace (P.normalized ^ n) := by
    rw [P.partition, P.partition]
    exact add_le_add_right (P.excess_antitone (by omega)) _
  have hf := he.trans (mul_le_mul_of_nonneg_left ht (by positivity))
  rw [sq] at hf
  have hv := (mul_le_mul_iff_left₀ (P.trace_pos n)).mp hf
  rw [P.partition] at hv
  linarith

theorem smaller {n : ℕ} (hr : P.excess n < 1) {i : X} (hi : i ≠ P.index) :
    P.ratio i < 1 := by
  refine lt_of_le_of_ne (P.ratio_le i) fun h => ?_
  have he := P.one_tail hi n
  rw [h,one_pow] at he
  exact hr.not_ge he

theorem geometric (r : ℝ) (h : ∀ i, i ≠ P.index → P.ratio i ≤ r)
    (k : ℕ) : P.excess (k+1) ≤ r^k * P.excess 1 := by
  unfold excess
  rw [Finset.mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (P.ratio_nonneg i) (h i (mem_erase.mp hi).1) _) (pow_nonneg (P.ratio_nonneg _) _)

end Quench.Heat.Peak
