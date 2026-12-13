module

public import Squeezing.WaveLocalizationBonds

@[expose] public section

/-!
# Finite differences on the number lattice
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset


/-- A diagonal function extends to negative integers so all shifts make sense. -/
abbrev Weight := ℤ → ℝ

def jump (f : Weight) (x : ℤ) := f (x+1)-f x

def diff : ℕ → Weight → Weight
  | 0, f => f
  | m+1, f => jump (diff m f)

theorem diff_zero (f : Weight) : diff 0 f = f := rfl

theorem diff_succ (m : ℕ) (f : Weight) (x : ℤ) :
    diff (m+1) f x = diff m f (x+1) - diff m f x := rfl

theorem diff_jump (m : ℕ) (f : Weight) : diff m (jump f) = jump (diff m f) := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg jump ih

def average (w : ℕ) (f : Weight) (x : ℤ) :=
  (∑ j ∈ range w, f (x+j)) / w

variable {w : ℕ} {f : Weight} {a b : ℝ} {x : ℤ}

theorem average_const (hw : 0 < w) (h : ∀ j : ℕ, j < w → f (x+j) = a) :
    average w f x = a := by
  rw [average,sum_congr rfl (g:=fun _ => a) (fun i hi => h i (mem_range.mp hi)),
    sum_const,card_range,nsmul_eq_mul,mul_comm]
  exact mul_div_cancel_right₀ _ (by positivity)

theorem average_bound (hw : 0 < w) (h : ∀ y, |f y| ≤ b) (x : ℤ) :
    |average w f x| ≤ b := by
  rw [average,abs_div,abs_of_nonneg (Nat.cast_nonneg w : (0:ℝ) ≤ w),div_le_iff₀ (by positivity)]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum fun (i : ℕ) _ => h (x+i)).trans
  rw [sum_const,card_range,nsmul_eq_mul,mul_comm]

theorem average_nonneg (h : ∀ y, 0 ≤ f y) (w : ℕ) (x : ℤ) :
    0 ≤ average w f x :=
  div_nonneg (sum_nonneg fun i _ => h (x+i)) (Nat.cast_nonneg _)

theorem jump_average (w : ℕ) (f : Weight) : jump (average w f) = average w (jump f) := by
  funext x
  rw [jump,average,average,average,←sub_div,←sum_sub_distrib]
  refine congrArg (· /(w:ℝ)) (sum_congr rfl ?_)
  intro i _
  rw [jump,show x+1+i = x+i+1 by ring]

theorem diff_average (m w : ℕ) (f : Weight) :
    diff m (average w f) = average w (diff m f) := by
  induction m with
  | zero => rfl
  | succ m ih => exact (congrArg jump ih).trans (jump_average w _)

theorem jump_average_eq (w : ℕ) (f : Weight) (x : ℤ) :
    jump (average w f) x = (f (x+w)-f x)/w := by
  rw [jump_average,average]
  refine congrArg (· /(w:ℝ)) ?_
  simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero,←add_assoc,jump]
    using sum_range_sub (fun j : ℕ => f (x+j)) w

theorem next_difference (h : ∀ y, |diff w f y| ≤ b) (n : ℕ) (x : ℤ) :
    |diff (w+1) (average n f) x| ≤ (2/(n:ℝ))*b := by
  change |jump (diff w (average n f)) x| ≤ _
  rw [diff_average,jump_average_eq,abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n),div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (h _) (h _))

end Squeezing.WaveQuantum
