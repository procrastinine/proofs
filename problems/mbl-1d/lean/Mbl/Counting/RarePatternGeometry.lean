module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Disjoint trials in the middle half of an interval

A box with first site b and length n has sites b through b+n−1.
The cut at c separates c and c+1. A trial uses l sites on either side
of that cut. Rounding the excluded quarters down to integers leaves
room for at least the integer part of n/(4l) disjoint trials.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.RarePattern

open Finset
open scoped Function

/-- Left endpoints of the n boxes of length n containing the origin. -/
def starts (n : ℕ) := Icc ((1:ℤ)-n) 0

@[simp] theorem card_starts (n : ℕ) : (starts n).card = n := by
  rw [starts,Int.card_Icc]
  omega

@[simp] theorem mem_starts {n : ℕ} {b : ℤ} : b ∈ starts n ↔ b ≤ 0 ∧ 0 < b + n := by
  rw [starts,mem_Icc]
  omega

/-- The sites used by the test at cut c. -/
def sites (l : ℕ) (c : ℤ) := Ioc (c-l) (c+l)

@[simp] theorem card_sites (l : ℕ) (c : ℤ) : (sites l c).card = 2*l := by
  rw [sites,Int.card_Ioc]
  omega

/-- All tested sites are in the middle half of the box. -/
def Central (n l : ℕ) (b c : ℤ) : Prop :=
  b + ↑(n/4) ≤ c-l+1 ∧ c+l < b + n - ↑(n/4)

theorem Central.mem {n l : ℕ} {b c : ℤ} (h : Central n l b c) {i : ℤ} (hi : i ∈ sites l c) :
    b + ↑(n/4) ≤ i ∧ i < b + n - ↑(n/4) := by
  rw [sites,mem_Ioc] at hi
  unfold Central at h
  omega

/-- Midpoint of the m-th block, numbered from zero. -/
def midpoint (n l : ℕ) (b : ℤ) (m : ℕ) : ℤ :=
  b + ↑(n/4) + (2 * (m:ℤ) + 1) * l - 1

variable {n l : ℕ} {b : ℤ}

private theorem separated {i j : ℕ} (h : i < j) :
    midpoint n l b i + l ≤ midpoint n l b j - l := by
  have hh : (i:ℤ)+1 ≤ (j:ℤ) := by omega
  unfold midpoint
  linarith only [mul_le_mul_of_nonneg_right hh (Int.natCast_nonneg l)]

theorem midpoint_injective (hl : 0 < l) : Function.Injective (midpoint n l b) := by
  intro i j hij
  rcases lt_trichotomy i j with h|h|h
  · have hh := separated (n := n) (l := l) (b := b) h
    omega
  · exact h
  · have hh := separated (n := n) (l := l) (b := b) h
    omega

theorem trials_disjoint (n l : ℕ) (b : ℤ) :
    Pairwise (Disjoint on (fun m => (sites l (midpoint n l b m) : Set ℤ))) := by
  intro i j h
  apply Set.disjoint_left.mpr
  intro k h₁ h₂
  simp only [mem_coe,sites,mem_Ioc] at h₁ h₂
  rcases lt_or_gt_of_ne h with h|h
  · have hh := separated (n := n) (l := l) (b := b) h
    omega
  · have hh := separated (n := n) (l := l) (b := b) h
    omega

theorem midpoint_central {m : ℕ} (hm : m < n/(4*l)) :
    Central n l b (midpoint n l b m) := by
  have hu := (Nat.mul_le_mul_right (4*l) (show m+1 ≤ n/(4*l) from hm)).trans
    (Nat.div_mul_le_self n (4*l))
  have hh : ((m:ℤ)+1)*(4*l) ≤ n := by exact_mod_cast hu
  have ht : (↑(n/4):ℤ) * 4 ≤ n := by exact_mod_cast Nat.div_mul_le_self n 4
  have hp : 0 ≤ (m:ℤ)*l := by positivity
  unfold Central midpoint
  constructor <;> linarith

end Mbl.Counting.RarePattern
