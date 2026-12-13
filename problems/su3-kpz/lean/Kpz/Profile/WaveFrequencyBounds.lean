module

public import Kpz.Profile.WaveFrequencyTail

/-!
# Tail estimates with errors that grow with radius

Suppose a truncated second moment differs from a power of order
two thirds by at most B times a power of order two thirds plus η.
The integral formula for the tail then gives an error of order
−4/3 + η without having to truncate at a second radius.
-/

@[expose] public section
noncomputable section

open Real Filter Set MeasureTheory
open scoped Topology ENNReal

namespace Kpz.Profile.Frequency

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {R A B η : ℝ}

lemma tail_integral_error (hR : 0 < R) (hη : η ≤ 1/3) (hB : 0 ≤ B)
    (h : ∀ r, R ≤ r → |second μ r - r^(2/3:ℝ)*A| ≤ B*r^(2/3+η)) :
    |(∫ r in Ioi R, 2*r^(-3:ℝ)*second μ r) - (3/2)*A*R^(-4/3:ℝ)| ≤
      2*B*R^(-4/3+η) := by
  have hb : -7/3+η < -1 := by linarith
  have hi := (integrableOn_Ioi_rpow_of_lt hb hR).const_mul (2*B)
  rw [← (model_integral hR A).2,← integral_sub (tail_eq μ hR).1 (model_integral hR A).1,
    ←Real.norm_eq_abs]
  refine le_trans (norm_integral_le_of_norm_le hi ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr' := hR.trans hr
    rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2*r^(-3:ℝ))]
    refine (mul_le_mul_of_nonneg_left (h r hr.le) (by positivity : 0 ≤ 2*r^(-3:ℝ))).trans_eq ?_
    rw [show -7/3+η = -3+(2/3+η) by ring,Real.rpow_add hr' (-3) (2/3+η)]
    ring
  rw [integral_const_mul,integral_Ioi_rpow_of_lt hb hR,show -7/3+η+1 = -4/3+η by ring]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ 2*B)
  have hh : 1 ≤ 4/3-η := by linarith
  rw [neg_div,← div_neg_eq_neg_div,show -(-4/3+η) = 4/3-η by ring]
  exact div_le_self (by positivity) hh

theorem tail_growth (hR : 0 < R) (hη : η ≤ 1/3) (hB : 0 ≤ B)
    (h : ∀ r, R ≤ r → |second μ r - r^(2/3:ℝ)*A| ≤ B*r^(2/3+η)) :
    |R^(4/3:ℝ)*tail μ R - A/2| ≤ 3*B*R^η := by
  have h₀ := tail_integral_error hR hη hB h
  have h₁ : |R^(-2:ℝ)*second μ R - A*R^(-4/3:ℝ)| ≤ B*R^(-4/3+η) := by
    rw [show R^(-4/3:ℝ) = R^(-2:ℝ)*R^(2/3:ℝ) by
      rw [← Real.rpow_add hR]; norm_num, mul_left_comm A,mul_comm A,← mul_sub,
      abs_mul,abs_of_pos (by positivity : 0 < R^(-2:ℝ))]
    refine (mul_le_mul_of_nonneg_left (h R le_rfl)
      (by positivity : 0 ≤ R^(-2:ℝ))).trans_eq ?_
    rw [mul_left_comm,← Real.rpow_add hR,show -2+(2/3+η) = -4/3+η by ring]
  have he : |tail μ R - A/2*R^(-4/3:ℝ)| ≤ 3*B*R^(-4/3+η) := by
    rw [(tail_eq μ hR).2]
    rw [abs_le] at h₀ h₁ ⊢
    constructor <;> linarith
  have hp : R^(4/3:ℝ)*R^(-4/3:ℝ) = 1 := by rw [← Real.rpow_add hR]; norm_num
  rw [show R^(4/3:ℝ)*tail μ R - A/2 =
      R^(4/3:ℝ)*(tail μ R - A/2*R^(-4/3:ℝ)) by
      rw [mul_sub,mul_left_comm _ (A/2) _,hp,mul_one],abs_mul,
    abs_of_pos (by positivity : 0 < R^(4/3:ℝ))]
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ R^(4/3:ℝ))).trans_eq ?_
  rw [mul_left_comm,← Real.rpow_add hR,show (4:ℝ)/3+(-4/3+η) = η by ring]

end Kpz.Profile.Frequency
