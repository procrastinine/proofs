module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Power bounds on the passage probability in the odd strip
-/

@[expose] public section
noncomputable section

open Finset Real

namespace Monitored.Winding

def frac (j : ℕ) : ℝ := (3 * (j : ℝ) + 1) / (3 * j + 2)

def stripProd (n : ℕ) : ℝ := ∏ j ∈ range n, frac j

lemma frac_pos (j : ℕ) : 0 < frac j := by
  unfold frac
  positivity

theorem frac_compare (j : ℕ) :
    j ≤ frac j ^ 3 * (j + 1 : ℝ) ∧ frac j ^ 3 * (j + 2 : ℝ) ≤ j + 1 := by
  unfold frac
  rw [div_pow,div_mul_eq_mul_div,div_mul_eq_mul_div,
    le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · linarith [show (0:ℝ) ≤ j by positivity]
  · have hh : 0 ≤ 27 * (j:ℝ)^2 + 25 * j + 6 := by positivity
    linarith

lemma stripProd_pos (n : ℕ) : 0 < stripProd n :=
  prod_pos fun j _ => frac_pos j

theorem stripProd_upper (n : ℕ) : stripProd n ^ 3 * (n + 1 : ℝ) ≤ 1 := by
  induction n with
  | zero => simp [stripProd]
  | succ n ih =>
    have h : stripProd (n+1) = stripProd n * frac n :=
      prod_range_succ _ _
    rw [h,mul_pow,mul_assoc,Nat.cast_succ, add_assoc,one_add_one_eq_two]
    exact (mul_le_mul_of_nonneg_left (frac_compare n).2
      (pow_nonneg (stripProd_pos n).le _)).trans ih

theorem stripProd_lower (n : ℕ) : 1/8 ≤ stripProd (n+1) ^ 3 * (n + 1 : ℝ) := by
  induction n with
  | zero => norm_num [stripProd,frac]
  | succ n ih =>
    have h : stripProd (n+1+1) = stripProd (n+1) * frac (n+1) :=
      prod_range_succ _ _
    rw [h,mul_pow,mul_assoc]
    have hh := (frac_compare (n+1)).1
    rw [Nat.cast_succ] at hh ⊢
    exact ih.trans (mul_le_mul_of_nonneg_left hh
      (pow_nonneg (stripProd_pos _).le _))

def coeff (m : ℕ) : ℝ :=
  (6 * m + 3) * (6 * m + 2) / ((4 * m + 3) * (4 * m + 2)) *
    ((3 * m + 2) / (3 * m + 1))

def passage (m : ℕ) := coeff m * stripProd (2*m + 1)

lemma bounds (m : ℕ) : coeff m ∈ Set.Icc (1 : ℝ) 5 := by
  unfold coeff
  rw [div_mul_div_comm]
  have h : 0 < ((4 * (m:ℝ) + 3) * (4 * m + 2)) * (3 * m + 1) := by positivity
  rw [Set.mem_Icc,le_div_iff₀ h,div_le_iff₀ h]
  constructor <;> linarith [show 0 ≤ (m:ℝ) by positivity, sq_nonneg (m:ℝ),
    show 0 ≤ (m:ℝ)^3 by positivity]

/-- A two-sided estimate at every integer width with no error in the exponent. -/
theorem strip_bound (m : ℕ) :
    passage m ^ 3 * (2 * (m : ℝ) + 1) ∈ Set.Icc (1/8 : ℝ) 125 := by
  have h₀ := (bounds m).1
  have h₁ := stripProd_lower (2*m)
  have h₂ := stripProd_upper (2*m+1)
  push_cast at h₁ h₂
  have h₃ : 0 ≤ stripProd (2*m+1)^3 := pow_nonneg (stripProd_pos _).le _
  have h₄ : 0 ≤ stripProd (2*m+1)^3 * (2*(m:ℝ)+1) := by positivity
  unfold passage
  rw [mul_pow,mul_assoc]
  constructor
  · exact h₁.trans (le_mul_of_one_le_left h₄ (one_le_pow₀ h₀))
  · have h₅ := pow_le_pow_left₀ (zero_le_one.trans h₀) (bounds m).2 3
    exact (mul_le_mul h₅ (show stripProd (2*m+1)^3 * (2*(m:ℝ)+1) ≤ 1 by linarith)
      h₄ (by norm_num)).trans (by norm_num)

end Monitored.Winding
