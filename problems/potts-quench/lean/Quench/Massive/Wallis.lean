module

public import Mathlib.Analysis.Real.Pi.Wallis
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Tactic.LinearCombination

/-!
# Wallis bounds for square-root singularities
-/

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace Quench.Bethe.Massive

variable {n j : ℕ} {r a b : ℝ} {z c : ℂ}

/-- Coefficients of the square root at one. -/
def bin (n : ℕ) := Ring.choose (1/2:ℝ) n

@[simp] theorem bin_zero : bin 0 = 1 := Ring.choose_zero_right _
@[simp] theorem bin_one : bin 1 = 1/2 := Ring.choose_one_right _

theorem bin_succ (n : ℕ) : (n+1:ℝ) * bin (n+1) = bin n * (1/2 - n) := by
  have h := Ring.choose_smul_choose (1/2:ℝ) (Nat.le_succ n)
  simpa only [Nat.choose_succ_self_right,show n.succ - n = 1 by omega,
    Ring.choose_one_right,nsmul_eq_mul,Nat.cast_succ,bin] using h

theorem bin_abs_le (n : ℕ) : |bin n| ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := congrArg abs (bin_succ n)
    rw [abs_mul,abs_of_pos (by positivity : 0 < (n:ℝ)+1),abs_mul] at h
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ)+1)
    rw [h,mul_one]
    exact (mul_le_of_le_one_left (abs_nonneg _) ih).trans (abs_le.mpr ⟨by linarith,by linarith⟩)

/-- Removing the alternating sign gives a positive sequence from index one. -/
def mag (n : ℕ) := (-1 : ℝ)^(n+1) * bin n

def normalized (n : ℕ) := 2 * √π * n * √(n:ℝ) * mag n

theorem mag_succ (n : ℕ) : mag (n+1) = (2*(n:ℝ)-1)/(2*n+2) * mag n := by
  rw [mag,mag,pow_succ _ (n+1)]
  field_simp
  linear_combination -2*bin_succ n

theorem mag_pos (hn : 0 < n) : 0 < mag n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [mag]
  | succ n hn ih =>
    rw [mag_succ]
    have ht : (1:ℝ) ≤ n := by exact_mod_cast hn
    exact mul_pos (div_pos (by linarith) (by positivity)) ih

/-- An exact identity lets the elementary Wallis product control the error. -/
theorem wallis_identity (n : ℕ) :
    Wallis.W n * (2*n+1) * ((2*(n:ℝ)-1) * mag n)^2 = 1 := by
  induction n with
  | zero => norm_num [Wallis.W,mag]
  | succ n ih =>
    rw [Wallis.W_succ,mag_succ]
    push_cast
    have he : 2*((n:ℝ)+1)-1 = 2*n+1 := by ring
    have hf : 2*((n:ℝ)+1)+1 = 2*n+3 := by ring
    rw [he,hf]
    calc
      _ = Wallis.W n * (2*n+1) * ((2*(n:ℝ)-1) * mag n)^2 := by field_simp
      _ = 1 := ih

end Quench.Bethe.Massive
end
