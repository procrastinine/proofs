module

public import Mbl.Limits.EdgeCharge

/-!
# Quantitative bounds for half-line time averages

The equation for the second amplitude determines the time average of
each first amplitude from that of the edge spin, up to an explicit
error of order inverse time at fixed site. Pairing with a finite piece
of the edge profile converts this to a bound on the edge average alone.
-/

@[expose] public section

noncomputable section

namespace Mbl.Limits

open Filter MeasureTheory Finset Mbl.Memory Mbl.Memory.Ising Matrix
open scoped Topology Matrix.Norms.L2Operator

namespace Edge

/-- Accumulation of endpoint errors along the recurrence. -/
def response (h J : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => (1/2 + |h j| * response h J j) / |J j|

/-- Coefficient of the inverse-time error after pairing with a partial profile. -/
def timeCost (h J : ℕ → ℝ) (m : ℕ) : ℝ :=
  (∑ j ∈ range m, |r h J j| * response h J j) / mass h J m

variable {n m : ℕ} {h J : ℕ → ℝ} {M T : ℝ}

lemma avg_near {f : ℝ → ℝ} {c d : ℝ} (hf : Continuous f) (hT : 0 < T)
    (hb : ∀ t, |f t - c| ≤ d) : |avg f T - c| ≤ d := by
  have he : avg f T - c = (∫ t in (0:ℝ)..T, f t - c) / T := by
    rw [intervalIntegral.integral_sub (hf.intervalIntegrable 0 T)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, sub_div, mul_div_cancel_left₀ _ hT.ne', avg]
  rw [he, abs_div, abs_of_pos hT, div_le_iff₀ hT]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := T) (C := d) (f := fun t => f t - c)
    fun t _ => by rw [Real.norm_eq_abs]; exact hb t
  simpa [Real.norm_eq_abs, abs_of_pos hT] using hi

variable (hb : Bounded h J M) (hJ : ∀ j, J j ≠ 0)
include hb hJ

/-- Inverse-time rate of the time-averaged recurrence at a fixed site. -/
theorem response_bound (j : ℕ) (hT : 0 < T) :
    |avg (half h J j) T - r h J j * avg (half h J 0) T| ≤ response h J j / T := by
  induction j with
  | zero => simp [r, response]
  | succ j ih =>
    have he : avg (half h J (j+1)) T - r h J (j+1) * avg (half h J 0) T =
        (residual (half h J) h J j T + h j *
          (avg (half h J j) T - r h J j * avg (half h J 0) T)) / J j := by
      rw [residual, r]
      field_simp [hJ j]
      ring
    rw [he, abs_div, response, div_right_comm _ |J j| T]
    apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, add_div, mul_div_assoc]
    exact add_le_add (half_residual hb j hT) (mul_le_mul_of_nonneg_left ih (abs_nonneg _))

theorem average_charge (m : ℕ) (hT : 0 < T) :
    |avg (charge h J (half h J) m) T - mass h J m * avg (half h J 0) T| ≤
      (∑ j ∈ range m, |r h J j| * response h J j) / T := by
  have he : avg (charge h J (half h J) m) T =
      ∑ j ∈ range m, r h J j * avg (half h J j) T := by
    unfold avg charge
    have hc (j : ℕ) : Continuous (fun t => r h J j * half h J j t) :=
      continuous_const.mul (continuous_half hb j)
    rw [intervalIntegral.integral_finsetSum (fun j _ => (hc j).intervalIntegrable 0 T),
      sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul, mul_div_assoc]
  rw [he, mass, sum_mul, ← sum_sub_distrib, sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [sq, mul_assoc, ← mul_sub, abs_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (response_bound hb hJ j hT) (abs_nonneg _)

lemma average_bound {c d : ℝ} (hm : 0 < m) (hT : 0 < T)
    (hc : ∀ t, |charge h J (half h J) m t - c| ≤ d) :
    |avg (half h J 0) T - c / mass h J m| ≤ d / mass h J m + timeCost h J m / T := by
  have hcont : Continuous (charge h J (half h J) m) := by
    unfold charge
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_half hb j)
  have hp := mass_pos h J hm
  have he : avg (half h J 0) T - c / mass h J m =
      ((avg (charge h J (half h J) m) T - c) -
        (avg (charge h J (half h J) m) T - mass h J m * avg (half h J 0) T)) /
      mass h J m := by
    field_simp
    ring
  rw [he, abs_div, abs_of_pos hp, timeCost, div_right_comm _ (mass h J m) T, ← add_div]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add
    (avg_near hcont hT hc) (average_charge hb hJ m hT))) hp.le

/-- The estimate for arbitrary profiles requires no summability. -/
theorem average_abs (hm : 0 < m) (hT : 0 < T) :
    |avg (half h J 0) T| ≤ 1 / √(mass h J m) + timeCost h J m / T := by
  have hp := mass_pos h J hm
  have he : √(mass h J m) / mass h J m = 1 / √(mass h J m) := by
    rw [div_eq_div_iff hp.ne' (Real.sqrt_pos.mpr hp).ne', ← sq, Real.sq_sqrt hp.le, one_mul]
  have hu := average_bound hb hJ (c := 0) (d := √(mass h J m)) hm hT
    (fun t => by simpa using charge_norm hb m t)
  simpa only [zero_div, sub_zero, he] using hu

/-- For a normalizable profile the first term depends only on the omitted tail. -/
theorem average_tail (hs : Summable fun j => r h J j ^ 2) (hm : 0 < m) (hT : 0 < T) :
    |avg (half h J 0) T - 1 / mass h J m| ≤
      √(fullMass h J - mass h J m) / mass h J m + timeCost h J m / T :=
  average_bound hb hJ hm hT (charge_tail hb hJ hs m)

end Edge

end Mbl.Limits
