import Kpz.ThermalState.Layers

/-!
# Arbitrary exponential rates for a relative weight

The factorial estimate for consecutive layers can pay for an
exponential change of norm on the whole interval.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace Kpz.ThermalState.Layers

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : ℕ → Matrix ι ι ℂ} {A : Matrix ι ι ℂ} {K b : ℝ}

theorem scaled_layer (L : Layers H A K) (hb : 0 < b) (n : ℕ) :
    ‖imaginary (H n) 1 A - previous H A n 1‖ ≤
      ‖A‖ * Real.exp (2 * ‖H 0‖ + b*K*Real.exp K) * (1/b)^n := by
  refine (L.factorial n zero_le_one).trans ?_
  have hk := L.nonneg
  have hv := Real.pow_div_factorial_le_exp (b*K*Real.exp K) (by positivity) n
  rw [mul_one,one_pow,mul_one,Real.exp_add,Real.exp_nat_mul,Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le)
      (norm_nonneg A)) (by positivity))
  rw [mul_pow,mul_pow,one_div,inv_pow]
  field_simp
  exact le_rfl

theorem scaled_tail (L : Layers H A K) (hb : 2 ≤ b) {r n : ℕ} (hrn : r ≤ n) :
    ‖imaginary (H n) 1 A - imaginary (H r) 1 A‖ ≤
      ‖A‖ * Real.exp (2 * ‖H 0‖ + b*K*Real.exp K) * (1/b)^r := by
  let F (i : ℕ) := imaginary (H i) 1 A
  let c := ‖A‖ * Real.exp (2 * ‖H 0‖ + b*K*Real.exp K)
  have hc : 0 ≤ c := by unfold c; positivity
  have hp : 0 < b := by linarith
  have ht : 1/b ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hb
  have hq : 1/b < 1 := by linarith
  have hsum : F n - F r = ∑ i ∈ Finset.Ico r n, (F (i+1) - F i) := by
    rw [Finset.sum_Ico_eq_sub _ hrn,Finset.sum_range_sub,Finset.sum_range_sub,
      sub_sub_sub_cancel_right]
  change ‖F n - F r‖ ≤ c * (1/b)^r
  rw [hsum]
  calc
    _ ≤ ∑ i ∈ Finset.Ico r n, c * (1/b)^(i+1) :=
      norm_sum_le_of_le _ (fun i _ => L.scaled_layer hp (i+1))
    _ = (c * (1/b)) * ∑ i ∈ Finset.Ico r n, (1/b:ℝ)^i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [pow_succ]; ring
    _ ≤ (c * (1/b)) * ((1/b:ℝ)^r / (1-1/b)) :=
      mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one (by positivity) hq) (by positivity)
    _ ≤ _ := by
      rw [← mul_div_assoc,div_le_iff₀ (sub_pos.mpr hq),mul_right_comm c]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end Kpz.ThermalState.Layers
