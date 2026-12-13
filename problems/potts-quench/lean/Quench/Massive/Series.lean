module

public import Quench.Massive.Coefficient

/-!
# The leading Fourier coefficient of the product of two square roots
-/

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace Quench.Bethe.Massive

variable {n j : ℕ} {r a b : ℝ} {z c : ℂ}

theorem bin_real (ha : |a| < 1) :
    HasSum (fun n => bin n * a^n) (√(1+a)) := by
  have he : a ∈ Metric.eball (0:ℝ) 1 := by
    rw [← ENNReal.ofReal_one,Metric.eball_ofReal]; simpa using ha
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := 1/2)).hasSum he
  simpa [bin,Real.sqrt_eq_rpow,binomialSeries_apply,-FormalMultilinearSeries.apply_eq_prod_smul_coeff] using h

theorem bin_complex (hz : ‖z‖ < 1) :
    HasSum (fun n => (bin n:ℂ) * z^n) ((1+z)^(1/2:ℂ)) := by
  have he : z ∈ Metric.eball (0:ℂ) 1 := by
    rw [← ENNReal.ofReal_one,Metric.eball_ofReal]; simpa using hz
  have h := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := 1/2)).hasSum he
  simpa [bin,binomialSeries_apply,Complex.ofReal_choose,-FormalMultilinearSeries.apply_eq_prod_smul_coeff] using h

/-- The correlation of the two binomial series, with the radial power removed. -/
def corr (r : ℝ) (n : ℕ) := ∑' j, bin (n+j) * bin j * (r^2)^j

def profileCoeff (r : ℝ) (n : ℕ) := r^n * corr r n

def amplitude (n : ℕ) (r : ℝ) :=
  (2 * √π * n * √(n:ℝ) * (-1:ℝ)^(n+1)) * corr r n

def errorBound (r : ℝ) := ∑' j : ℕ, (1+3*(j:ℝ))*(r^2)^j

variable (hr : 0 < r) (hr' : r < 1)
include hr hr'

theorem corr_sum (n : ℕ) :
    HasSum (fun j => bin (n+j) * bin j * (r^2)^j) (corr r n) := by
  apply Summable.hasSum
  refine (summable_geometric_of_lt_one (sq_nonneg r) (by nlinarith : r^2 < 1)).of_norm_bounded ?_
  intro j
  rw [norm_mul,norm_mul,norm_pow,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg r)]
  exact mul_le_of_le_one_left (by positivity)
    ((mul_le_of_le_one_left (abs_nonneg _) (bin_abs_le _)).trans (bin_abs_le _))

theorem corr_bound (n : ℕ) : |corr r n| ≤ (1-r^2)⁻¹ := by
  rw [← Real.norm_eq_abs]
  refine (corr_sum hr hr' n).norm_le_of_bounded
    (hasSum_geometric_of_lt_one (sq_nonneg r) (by nlinarith : r^2 < 1)) ?_
  intro j
  rw [norm_mul,norm_mul,norm_pow,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg r)]
  exact mul_le_of_le_one_left (by positivity)
    ((mul_le_of_le_one_left (abs_nonneg _) (bin_abs_le _)).trans (bin_abs_le _))

theorem amplitude_sum (n : ℕ) :
    HasSum (fun j => shifted n j * (bin j * (-(r^2))^j)) (amplitude n r) := by
  apply ((corr_sum hr hr' n).mul_left (2 * √π * n * √(n:ℝ) * (-1:ℝ)^(n+1))).congr_fun
  intro j
  rw [shifted,mag,show n+j+1=n+1+j by omega,pow_add,neg_eq_neg_one_mul (r^2),mul_pow]
  have hs : (-1:ℝ)^j * (-1)^j = 1 := by rw [← mul_pow]; simp
  linear_combination (2 * √π * n * √(n:ℝ) * (-1:ℝ)^(n+1) * bin (n+j) * bin j * (r^2)^j) * hs

theorem errorBound_sum :
    HasSum (fun j : ℕ => (1+3*(j:ℝ))*(r^2)^j) (errorBound r) := by
  have h : ‖r^2‖ < 1 := by rw [norm_of_nonneg (sq_nonneg r)]; nlinarith
  apply Summable.hasSum
  simpa only [pow_one,add_mul,one_mul,mul_assoc] using
    (summable_geometric_of_norm_lt_one h).add
      ((summable_pow_mul_geometric_of_norm_lt_one 1 h).mul_left 3)

theorem amplitude_error (hn : 0 < n) :
    (n:ℝ) * |amplitude n r - √(1-r^2)| ≤ errorBound r := by
  have hh := bin_real (a := -(r^2)) (by rw [abs_neg,abs_of_nonneg (sq_nonneg r)];nlinarith)
  rw [← sub_eq_add_neg] at hh
  rw [← abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ)),← abs_mul,← Real.norm_eq_abs]
  refine (((amplitude_sum hr hr' n).sub hh).mul_left (n:ℝ)).norm_le_of_bounded
    (errorBound_sum hr hr') ?_
  intro j
  rw [← sub_one_mul,Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_pow,abs_neg,
    abs_of_nonneg (sq_nonneg r),abs_of_nonneg (Nat.cast_nonneg n),← mul_assoc]
  exact mul_le_mul (shifted_error hn j)
    (mul_le_of_le_one_left (by positivity) (bin_abs_le _)) (by positivity) (by positivity)

end Quench.Bethe.Massive
end
