module

public import Squeezing.ProductEnergyCut

@[expose] public section

/-!
# Even moments of an arbitrary quadratic form

The off-diagonal estimate uses a random cut, followed by the independent
bilinear estimate. Since the single-site variable lies between −1 and
2, diagonal terms cost at most four times the sum of the absolute
diagonal entries. The bound is uniform in the matrix size.
-/

noncomputable section
namespace Squeezing.ProductEnergy

open Exchange Finset

variable {N : ℕ}

namespace TwoPoint

def frobenius (W : Fin N → Fin N → ℝ) := Real.sqrt (∑ i, ∑ j, (W i j)^2)
def diagonalCost (W : Fin N → Fin N → ℝ) := ∑ i, |W i i|

theorem off_even (W : Fin N → Fin N → ℝ) (k : ℕ) :
    ∑ x, weight x * (bilinear (off W) x x)^(2*k) ≤
      (36*(k:ℝ)*frobenius W)^(2*k) := by
  have hh (x : Config N) : (bilinear (off W) x x)^(2*k) ≤
      ∑ b, fair b * (4*bilinear (cut W b) x x)^(2*k) := by
    rw [recover]
    exact Real.pow_arith_mean_le_arith_mean_pow_of_even univ fair _
      (fun b _ => fair_nonneg b) (fair_total N) (even_two_mul k)
  apply le_trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hh x) (weight_nonneg x))
  have he (x b : Config N) :
      weight x * (fair b * (4*bilinear (cut W b) x x)^(2*k)) =
      fair b * (4:ℝ)^(2*k) * (weight x * (bilinear (cut W b) x x)^(2*k)) := by
    rw [mul_pow]
    ring
  simp_rw [Finset.mul_sum,he]
  rw [sum_comm]
  simp_rw [←Finset.mul_sum]
  apply le_trans (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (cut_even W b k)
    (mul_nonneg (fair_nonneg b) (by positivity)))
  rw [←sum_mul,←sum_mul,fair_total,one_mul,←mul_pow,frobenius]
  exact le_of_eq (by congr 1; ring)

theorem split_diagonal (W : Fin N → Fin N → ℝ) (x : Config N) :
    bilinear W x x = bilinear (off W) x x + ∑ i, W i i * (value x i)^2 := by
  unfold bilinear
  rw [←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have he (j : Fin N) : W i j * value x i * value x j =
      off W i j * value x i * value x j + if i=j then W i i * (value x i)^2 else 0 := by
    by_cases h : i=j
    · subst j
      simp [off,sq,mul_assoc]
    simp [off,h]
  simp_rw [he]
  rw [sum_add_distrib,sum_ite_eq,ite_eq_left (mem_univ _)]

theorem diagonal_estimate (W : Fin N → Fin N → ℝ) (x : Config N) :
    |∑ i, W i i * (value x i)^2| ≤ 4 * diagonalCost W := by
  apply (abs_sum_le_sum_abs _ _).trans
  rw [diagonalCost,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul,abs_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (abs_nonneg _)
    (value_abs x i) 2).trans_eq (by norm_num)) (abs_nonneg _)

theorem two_terms (x y : ℝ) (k : ℕ) :
    (x+y)^(2*k) ≤ (2:ℝ)^(2*k)/2 * (x^(2*k) + y^(2*k)) := by
  have hh := (even_two_mul k).convexOn_pow.2 (Set.mem_univ (2*x)) (Set.mem_univ (2*y))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul,show (1:ℝ)/2*(2*x)+1/2*(2*y)=x+y by ring,mul_pow (2:ℝ)] at hh
  exact hh.trans_eq (by ring)

theorem quadratic_even (W : Fin N → Fin N → ℝ) (k : ℕ) :
    ∑ x, weight x * (bilinear W x x)^(2*k) ≤
      (72*(k:ℝ)*(frobenius W+diagonalCost W))^(2*k) := by
  by_cases hk : k = 0
  · simp [hk,weight_total]
  let D := 36*(k:ℝ)*(frobenius W+diagonalCost W)
  have hf : 0 ≤ frobenius W := by unfold frobenius; positivity
  have hd : 0 ≤ diagonalCost W := by unfold diagonalCost; positivity
  have hn : (1:ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
  have ho : ∑ x, weight x * (bilinear (off W) x x)^(2*k) ≤ D^(2*k) := by
    apply (off_even W k).trans
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right hd) (by positivity)) _
  have hu (x : Config N) : (bilinear W x x)^(2*k) ≤
      (2:ℝ)^(2*k)/2 * ((bilinear (off W) x x)^(2*k)+D^(2*k)) := by
    rw [split_diagonal]
    apply (two_terms _ _ k).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add_right
    rw [←(even_two_mul k).pow_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    apply (diagonal_estimate W x).trans
    exact mul_le_mul (by linarith only [hn]) (le_add_of_nonneg_left hf) hd (by positivity)
  apply le_trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hu x) (weight_nonneg x))
  simp_rw [mul_left_comm (weight _) ((2:ℝ)^(2*k)/2),←Finset.mul_sum]
  simp_rw [mul_add (weight _),sum_add_distrib,←sum_mul,weight_total,one_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add_left ho _) (by positivity))
  conv_rhs => rw [show 72*(k:ℝ)*(frobenius W+diagonalCost W) = 2*D by unfold D; ring,
    mul_pow (2:ℝ) D]
  exact le_of_eq (by ring)

end TwoPoint

theorem comparison_quadratic (W : Fin N → Fin N → ℝ) (k : ℕ) :
    (∑ x : Config N, (∏ i, coin (1/3) (x i)) *
      (∑ i, ∑ j, W i j * (if x i then (2:ℝ) else -1) * (if x j then (2:ℝ) else -1))^(2*k)) ≤
      (72*(k:ℝ)*(Real.sqrt (∑ i, ∑ j, (W i j)^2) + ∑ i, |W i i|))^(2*k) :=
  TwoPoint.quadratic_even W k

end Squeezing.ProductEnergy
