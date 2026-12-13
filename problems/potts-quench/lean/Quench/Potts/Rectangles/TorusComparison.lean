module

public import Quench.Potts.BarePowers

/-!
# A finite-size bound for exchanging a quantum cylinder and a square lattice rectangle
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Real Matrix

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {n m : ℕ} {l : ℝ}
  {P : Bulk l} (D : Calibrated C P) (Ω : Vacuum (finRotate n) C) {z : ℂ}

variable {a b t u : ℝ}

open Spatial Cubic

variable {k : ℕ} (L : RowLine C (finRotate n))

theorem square_comparison {ι : Type*} [Fintype ι] {x y : ι → ℝ} {r : ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (h : ∀ i, |x i - y i| ≤ r) :
    |(∑ i, x i ^ 2) - ∑ i, y i ^ 2| ≤ r * ((∑ i, x i) + ∑ i, y i) := by
  rw [← sum_sub_distrib,← sum_add_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [sq_sub_sq,mul_comm,abs_mul,abs_of_nonneg (add_nonneg (hx i) (hy i))]
  exact mul_le_mul_of_nonneg_right (h i) (add_nonneg (hx i) (hy i))

include D in
theorem Calibrated.torus_error (hn : 0 < n) (hs : 1/(n:ℝ) ≤ radius 0) (hk : 1 ≤ k) :
    |rectangleTrace C P n (2*k) (1/2) - ring C (bulkEnergy C) ((2*(k:ℝ))/velocity l) n| ≤
      bareError C n k * (rectangleTrace C P n k (1/2) +
        ring C (bulkEnergy C) ((k:ℝ)/velocity l) n) := by
  obtain ⟨S⟩ := row_spectrum C n
  have hz : (1/2:ℂ).re = 1/2 := by norm_num
  rw [S.sum_eq D _ hz,S.sum_eq D _ hz,D.partition_sum S,D.partition_sum S,two_mul k]
  have h (i : Fin n → C) :
      exp (-(2*k * (S.line i).rate P)) = exp (-(k * (S.line i).rate P))^2 := by
    rw [sq,← exp_add]
    congr 1
    ring
  simp only [show ∀ (x : ℝ), x^(k+k) = (x^k)^2 by intro x;rw [pow_add,sq],h]
  exact square_comparison (fun _ => by positivity) (fun _ => (exp_pos _).le)
    (fun i => D.bare_power (S.line i) hn hs hk)

namespace Cubic

def aspectError (C : Type*) [Fintype C] (a b : ℝ) :=
  (powerConstant * (27 / a^2 + b) + b * bound 0) * exp (penalty C * b)

theorem aspectError_pos (C : Type*) [Fintype C] (a : ℝ) (hb : 0 < b) : 0 < aspectError C a b := by
  have := powerConstant_pos
  have := bound_pos 0
  unfold aspectError
  positivity

theorem error_bound (C : Type*) [Fintype C] [Nonempty C]
    (ha : 0 < a) (hn : 0 < n) (h₁ : a*n ≤ (k:ℝ)) (h₂ : (k:ℝ) ≤ b*n) :
    bareError C n k ≤ aspectError C a b / (n:ℝ)^2 := by
  have h : 0 < (k:ℝ) := lt_of_lt_of_le (by positivity) h₁
  have hf : (27:ℝ)/ (k:ℝ)^2 ≤ 27/(a*n)^2 := by
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ (by positivity) h₁ _)
  have hg : penalty C * k / n ≤ penalty C * b := by
    rw [div_le_iff₀ (by positivity),mul_assoc]
    exact mul_le_mul_of_nonneg_left h₂ (penalty_nonneg C)
  have := bound_pos 0
  have := powerConstant_pos
  have h₀ := h.trans_le h₂
  unfold bareError
  refine le_trans (mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add hf (mul_le_mul_of_nonneg_right h₂ (by positivity))) powerConstant_pos.le)
    (mul_le_mul_of_nonneg_right h₂ (by positivity))) (exp_le_exp.mpr hg)
      (exp_pos _).le (by positivity)) ?_
  unfold aspectError
  exact le_of_eq (by field_simp)

end Cubic


namespace TorusBound

variable (H : TorusBound C P)
include H D

theorem approximate (ha : 0 < a) (hb : 0 < b) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, Even n →
      ∀ k : ℕ, Even k → a*n ≤ (k:ℝ) → (k:ℝ) ≤ b*n →
      |rectangleTrace C P n (2*k) (1/2) - ring C (bulkEnergy C) ((2*(k:ℝ))/velocity l) n| ≤
        K / (n:ℝ)^2 := by
  obtain ⟨B,hB,h⟩ := H.even_partition D ha b
  let A := exp (H.growth*b + H.growth/a) * H.bound
  have hA : 0 < A := mul_pos (exp_pos _) H.bound_pos
  have he := aspectError_pos C a hb
  refine ⟨aspectError C a b * (A+B), by positivity,?_⟩
  have ht : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,ht.eventually (gt_mem_nhds (radius_pos 0))]
    with n hn hs
  intro hen k hek h₁ h₂
  have hk : 0 < k := by exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < a*n) h₁)
  have hu : rectangleTrace C P n k (1/2) ≤ A :=
    H.compact ha b hn hk hen hek h₁ h₂ (by norm_num) (by simpa using H.positive.le)
  have hh := h n hn hen k h₁ h₂
  refine (D.torus_error hn hs.le hk).trans ?_
  rw [mul_div_right_comm]
  refine (mul_le_mul_of_nonneg_left (add_le_add hu hh) (bareError_nonneg C n k)).trans ?_
  exact mul_le_mul_of_nonneg_right (error_bound C ha hn h₁ h₂) (by positivity)

end TorusBound
end Quench.Potts
end
