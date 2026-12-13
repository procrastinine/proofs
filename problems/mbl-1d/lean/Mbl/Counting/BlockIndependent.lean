module

public import Mbl.Counting.BlockAngles

/-!
# Cost of subtracting the product law

At a frequency difference of k grid spacings the product contribution
is bounded by exp(−2k²). Each row has sum at most two, including the
diagonal, which bounds the subtraction by 2/q after normalization.
-/

@[expose] public section

noncomputable section

namespace Mbl.Counting

open Finset
open scoped BigOperators

namespace Block

private theorem row (n : ℕ) :
    ∑ i ∈ range n, (1/3 : ℝ)^(n-i) ≤ 1/2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ]
    have he : ∑ i ∈ range n, (1/3 : ℝ)^(n+1-i) =
        (∑ i ∈ range n, (1/3 : ℝ)^(n-i)) * (1/3) := by
      rw [sum_mul]
      refine sum_congr rfl fun i hi => ?_
      have h := mem_range.mp hi
      rw [show n+1-i = n-i+1 by omega,pow_succ]
    rw [he,show n+1-n = 1 by omega,pow_one]
    linarith

private theorem gaussian_row (n : ℕ) :
    ∑ i ∈ range n, Real.exp (-2*((n : ℝ)-i)^2) ≤ 1/2 := by
  refine le_trans (sum_le_sum fun i hi => ?_) (row n)
  have hh := mem_range.mp hi
  have hd : (1 : ℝ) ≤ (n : ℝ)-i := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (by omega : 1+i ≤ n)
  have hr : Real.exp (-2) ≤ 1/3 := by
    rw [Real.exp_neg,one_div]
    exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr
      (by linarith [Real.add_one_le_exp 2])
  apply le_trans _ (pow_le_pow_left₀ (Real.exp_pos _).le hr (n-i))
  rw [← Real.exp_nat_mul,Real.exp_le_exp,Nat.cast_sub hh.le]
  nlinarith [mul_le_mul_of_nonneg_left hd (zero_le_one.trans hd)]

private theorem gaussian (q : ℕ) :
    ∑ i ∈ range q, ∑ j ∈ range q, Real.exp (-2*((i : ℝ)-j)^2) ≤ 2*q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_range_succ]
    simp only [sum_range_succ (n := q),sum_add_distrib,sub_self,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,mul_zero,Real.exp_zero,Nat.cast_succ]
    have hleft : ∑ i ∈ range q, Real.exp (-2*((i : ℝ)-q)^2) ≤ 1/2 := by
      have hsq (i : ℕ) : ((q : ℝ)-i)^2 = ((i : ℝ)-q)^2 := by ring
      simpa only [hsq] using gaussian_row q
    linarith [gaussian_row q]

/-- Subtracting an independent contribution bounded by exp(−n θ²/2)
costs at most 2q before division by q². -/
theorem independent {a : ℝ} {q n : ℕ} (hq : 0 < q) (hn : 4 * (q : ℝ)^2 ≤ n * a^2)
    {F : ℝ → ℝ} (ha : 0 ≤ a)
    (hf : ∀ θ : ℝ, |θ| ≤ a → F θ ≤ Real.exp (-(n : ℝ) * θ^2 / 2)) :
    ∑ i ∈ range q, ∑ j ∈ range q, F (angle a q i j) ≤ 2*q := by
  refine le_trans (sum_le_sum fun i hi => sum_le_sum fun j hj => ?_) (gaussian q)
  refine (hf _ (angle_bound ha hi hj)).trans (Real.exp_le_exp.mpr ?_)
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [angle,mul_pow,div_pow]
  field_simp
  linarith [mul_le_mul_of_nonneg_right hn (sq_nonneg ((i : ℝ)-j))]

end Block

end Mbl.Counting
