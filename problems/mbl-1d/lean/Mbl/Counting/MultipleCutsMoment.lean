module

public import Mbl.Counting.MultipleCutsTail
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Jensen

/-!
# Exponential moments for disjoint observations

We use the joint spectral probabilities of the disjoint measurements.
The tested orthogonal family may be incomplete. Its weighted probabilities
are bounded by the product probabilities of the reference state.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.MultipleCuts

open Finset Real

private theorem chord {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) :
    exp x ≤ 1 + (exp 1-1)*x := by
  have he := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ 1)
    (sub_nonneg.mpr h.2) h.1 (sub_add_cancel 1 x)
  simp only [smul_eq_mul,mul_zero,mul_one,zero_add,exp_zero] at he
  linarith

variable {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq J]
    {Y : J → Type*} [∀ j, Fintype (Y j)]

private theorem one_factor {P : Type*} [Fintype P]
    (p f : P → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 1) :
    ∑ i, p i * exp (f i) ≤ exp ((exp 1-1)*∑ i, p i * f i) := by
  refine (sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (chord (hf i)) (hp i)).trans ?_
  simp only [mul_add,mul_one, Finset.sum_add_distrib,hs]
  simp_rw [mul_left_comm (p _) (exp 1-1),← mul_sum]
  rw [add_comm]
  exact add_one_le_exp _

/-- Jensen's inequality on each vector and factorization over disjoint
regions. The output is the exponential moment used by `chernoff`. -/
theorem product_moment (w : ι → ℝ) (p : (j : J) → Y j → ℝ)
    (q : ι → ((j : J) → Y j) → ℝ) (D : (j : J) → Y j → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ j y, 0 ≤ p j y) (hps : ∀ j, ∑ y, p j y = 1)
    (hq : ∀ i y, 0 ≤ q i y) (hqs : ∀ i, ∑ y, q i y = 1)
    (hm : ∀ y, ∑ i, w i * q i y ≤ ∏ j, p j (y j))
    (hd : ∀ j y, D j y ∈ Set.Icc (0:ℝ) 1) :
    ∑ i, w i * exp (∑ j, ∑ y, q i y * D j (y j)) ≤
      exp ((exp 1-1) * ∑ j, ∑ y, p j y * D j y) := by
  let f (y : (j : J) → Y j) := ∑ j, D j (y j)
  have hh (i) : exp (∑ j, ∑ y, q i y * D j (y j)) ≤ ∑ y, q i y * exp (f y) := by
    rw [sum_comm]
    have he := convexOn_exp.map_sum_le (fun y _ => hq i y) (hqs i)
      (fun y _ => Set.mem_univ (f y))
    simpa only [smul_eq_mul,f,mul_sum] using he
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hh i) (hw i)).trans ?_
  simp_rw [Finset.mul_sum,← mul_assoc]
  rw [sum_comm]
  simp_rw [← Finset.sum_mul]
  refine (sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hm y) (exp_pos (f y)).le).trans ?_
  simp only [f, Real.exp_sum, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := Y) (fun j y => p j y * exp (D j y))]
  apply Finset.prod_le_prod₀
  · exact fun i _ => sum_nonneg fun y _ => mul_nonneg (hp i y) (exp_pos _).le
  · intro i _
    simpa only [Finset.mul_sum, ← mul_assoc, Real.exp_sum] using
      one_factor (p i) (D i) (hp i) (hps i) (hd i)

end Mbl.Counting.MultipleCuts

