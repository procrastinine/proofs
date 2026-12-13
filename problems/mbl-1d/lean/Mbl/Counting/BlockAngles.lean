module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# A finite family of tests for the charge of a block

Taking the difference of two independent uniform angles on a finite
grid gives a nonnegative cosine kernel. The kernel stays large for
every displacement of modulus at most twice the prescribed radius.
-/

@[expose] public section

noncomputable section

namespace Mbl.Counting

open Finset
open scoped BigOperators

namespace Block

/-- An angular grid of q points in [0,a), used through differences
of two grid values. -/
def angle (a : ℝ) (q i j : ℕ) := ((i : ℝ)-j) * (a/q)

/-- The unnormalized sum over all q² pairs of angles. -/
def kernel (a : ℝ) (q : ℕ) (x : ℝ) :=
  ∑ i ∈ range q, ∑ j ∈ range q, Real.cos (angle a q i j * x)

variable {a x R : ℝ} {q i j : ℕ}

theorem angle_bound (ha : 0 ≤ a) (hi : i ∈ range q) (hj : j ∈ range q) :
    |angle a q i j| ≤ a := by
  have hq : (0 : ℝ) < q := by exact_mod_cast (Nat.zero_le i).trans_lt (mem_range.mp hi)
  have h₁ : (i : ℝ) ≤ q := by exact_mod_cast (mem_range.mp hi).le
  have h₂ : (j : ℝ) ≤ q := by exact_mod_cast (mem_range.mp hj).le
  have hd : |(i : ℝ)-j| ≤ q := abs_sub_le_iff.mpr
    ⟨(sub_le_self _ (Nat.cast_nonneg _)).trans h₁,
      (sub_le_self _ (Nat.cast_nonneg _)).trans h₂⟩
  rw [angle,abs_mul,abs_of_nonneg (div_nonneg ha hq.le)]
  exact (mul_le_mul_of_nonneg_right hd (div_nonneg ha hq.le)).trans_eq
    (mul_div_cancel₀ _ hq.ne')

/-- Cancellation away from the target interval cannot make the
average negative, since it is the sum of two real squares. -/
theorem kernel_nonneg (a : ℝ) (q : ℕ) (x : ℝ) : 0 ≤ kernel a q x := by
  let z (i : ℕ) := (i : ℝ) * (a/q) * x
  have he (i j : ℕ) : angle a q i j * x = z i - z j := by
    simp only [angle,z,sub_mul]
  have hh : kernel a q x = (∑ i ∈ range q, Real.cos (z i))^2 +
      (∑ i ∈ range q, Real.sin (z i))^2 := by
    simp only [kernel,he,Real.cos_sub,sum_add_distrib,← mul_sum,← sum_mul,sq]
  rw [hh]
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- On the event |x| ≤ 2R every cosine contributes at least 3/4. -/
theorem kernel_close (ha : 0 ≤ a) (hR : a * (2*R) ≤ 1/2) (hx : |x| ≤ 2*R) (q : ℕ) :
    (3/4 : ℝ)*q^2 ≤ kernel a q x := by
  calc
    _ = ∑ _i ∈ range q, ∑ _j ∈ range q, (3/4 : ℝ) := by
      rw [sum_const,card_range,nsmul_eq_mul,sum_const,card_range,nsmul_eq_mul]
      ring
    _ ≤ _ := by
      refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
      have hh : |angle a q i j * x| ≤ 1/2 := by
        rw [abs_mul]
        exact (mul_le_mul (angle_bound ha hi hj) hx (abs_nonneg _) ha).trans hR
      have hs := pow_le_pow_left₀ (abs_nonneg _) hh 2
      rw [sq_abs] at hs
      exact le_trans (by linarith : (3/4 : ℝ) ≤ 1 - (angle a q i j * x)^2/2)
        Real.one_sub_sq_div_two_le_cos

end Block

end Mbl.Counting
