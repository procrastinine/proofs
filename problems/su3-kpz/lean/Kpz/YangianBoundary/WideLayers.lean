import Kpz.ThermalState.Layers

/-!
# Arbitrarily fast exponential estimates for imaginary-time layers

A layer of a finite-range Hamiltonian can join more than one site
on either side of the cut. The factorial estimate gives the desired
error per site by increasing the exponential rate per layer.
-/

noncomputable section

open Matrix Finset Filter Topology
open scoped Matrix.Norms.L2Operator

namespace Kpz.ThermalState

namespace Layers

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : ℕ → Matrix ι ι ℂ} {A : Matrix ι ι ℂ} {K : ℝ}
    (L : Layers H A K) (w : ℕ)

def radiusCost (K : ℝ) (w : ℕ) := Real.exp (2^w * K * Real.exp K)

include L

theorem wide_geometric (n : ℕ) :
    ‖imaginary (H n) 1 A - previous H A n 1‖ ≤
      ‖A‖ * (Real.exp (2 * ‖H 0‖) * radiusCost K w) * (1/2)^(w*n) := by
  refine (L.factorial n zero_le_one).trans ?_
  have hk := L.nonneg
  have hv := Real.pow_div_factorial_le_exp ((2:ℝ)^w*K*Real.exp K) (by positivity) n
  rw [mul_one, one_pow, mul_one, Real.exp_add, Real.exp_nat_mul]
  unfold radiusCost
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le)
      (norm_nonneg A)) (by positivity))
  rw [mul_pow, mul_pow, ← pow_mul, one_div, inv_pow]
  field_simp
  exact le_rfl

theorem wide_truncation (hw : 1 ≤ w) {r n : ℕ} (hrn : r ≤ n) :
    ‖imaginary (H n) 1 A - imaginary (H r) 1 A‖ ≤
      ‖A‖ * (Real.exp (2 * ‖H 0‖) * radiusCost K w) * (1/2)^(w*r) := by
  let F (i : ℕ) := imaginary (H i) 1 A
  let c := ‖A‖ * (Real.exp (2 * ‖H 0‖) * radiusCost K w)
  have hc : 0 ≤ c := by unfold c radiusCost; positivity
  have hsum : F n - F r = ∑ i ∈ Ico r n, (F (i+1) - F i) := by
    rw [sum_Ico_eq_sub _ hrn, sum_range_sub, sum_range_sub, sub_sub_sub_cancel_right]
  change ‖F n - F r‖ ≤ c * (1/2)^(w*r)
  rw [hsum]
  have h : (1/2:ℝ)^w ≤ 1/2 :=
    (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) ≤ 1) hw).trans_eq (pow_one _)
  calc
    _ ≤ ∑ i ∈ Ico r n, c * (1/2)^(w*(i+1)) :=
      norm_sum_le_of_le _ (fun i _ => L.wide_geometric w (i+1))
    _ = (c * (1/2)^w) * ∑ i ∈ Ico r n, ((1/2:ℝ)^w)^i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [pow_mul,pow_succ]; ring
    _ ≤ (c * (1/2)^w) * (((1/2:ℝ)^w)^r / (1-(1/2)^w)) :=
      mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one (by positivity) (by linarith))
        (by positivity)
    _ ≤ _ := by
      rw [pow_mul, ← mul_div_assoc, div_le_iff₀ (by linarith), mul_right_comm c]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end Layers
end Kpz.ThermalState
