module

public import Quench.Potts.CubicDispersion

/-!
# From a local cubic comparison to a bound on all powers
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Cubic

open Real

variable {x y a b M m t : ℝ}

/-- A Lipschitz estimate that retains the decay of both exponentials. -/
theorem exp_sub_le (h : exp x ≤ M) :
    exp x - exp y ≤ |x-y| * M := by
  have he := mul_le_mul_of_nonneg_right (add_one_le_exp (y-x)) (exp_pos x).le
  rw [← exp_add,sub_add_cancel] at he
  calc
    _ ≤ (x-y)*exp x := by linarith
    _ ≤ |x-y| * exp x := mul_le_mul_of_nonneg_right (le_abs_self _) (exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem exp_difference (h₁ : exp x ≤ M) (h₂ : exp y ≤ M) :
    |exp x - exp y| ≤ |x-y| * M := by
  apply abs_le.mpr
  exact ⟨by linarith [exp_sub_le (y := x) h₂,show |y-x| * M = |x-y| * M by rw [abs_sub_comm]],
    exp_sub_le h₁⟩

theorem decay (ht : 0 ≤ t) (hx : x ≤ b) : exp (-(t*b)) ≤ exp (-(t*x)) :=
  exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hx ht))

theorem decay_power (k : ℕ) (ha : 0 ≤ a) (hx : x ≤ 1-a) :
    a^k ≤ exp (-(k*x)) := by
  rw [← mul_neg,exp_nat_mul]
  exact pow_le_pow_left₀ ha (by linarith [add_one_le_exp (-x)]) k

theorem difference_power (k : ℕ) (ha : 0 < a) (hx : x ≤ 1-a) (hy : x ≤ b) :
    |a^k - exp (-(k*b))| ≤ k * |-log a - b| * exp (-(k*x)) := by
  have he : exp (k*log a) = a^k := by rw [exp_nat_mul,exp_log ha]
  have h := exp_difference (he.symm ▸ decay_power k ha.le hx : exp (k*log a) ≤ exp (-(k*x)))
    (decay (by positivity) hy)
  rw [he,show k*log a - -(k*b) = -(k * (-log a - b)) by ring,abs_neg,abs_mul,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ k)] at h
  exact h

/-- This constant also absorbs all levels outside the small neighbourhood
where the logarithmic comparison is available. -/
def powerConstant := 2 * bound 0 + 2 / radius 0 ^ 3

theorem powerConstant_pos : 0 < powerConstant := by
  have := radius_pos 0
  have := bound_pos 0
  unfold powerConstant
  positivity

theorem weighted {k : ℕ} (hk : 1 ≤ k) (ha : 0 ≤ a) (hx : x ≤ 1-a) (hy : x ≤ b)
    (hm : 0 ≤ m) (hd : m ≤ radius 0 → 0 < a ∧ |-log a - b| ≤ 2 * bound 0 * m^3) :
    |a^k - exp (-(k*b))| ≤ powerConstant * k * m^3 * exp (-(k*x)) := by
  have ht : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hr := radius_pos 0
  have hb := bound_pos 0
  rcases le_total m (radius 0) with h|h
  · obtain ⟨hp,he⟩ := hd h
    refine (difference_power k hp hx hy).trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
    refine (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg k)).trans ?_
    rw [← mul_assoc,mul_comm (k:ℝ)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (by positivity)) (by positivity)
  have he : 2 ≤ powerConstant * k * m^3 := by
    have hu : 2 ≤ (2 / radius 0 ^ 3) * m^3 :=
      (show 2 = (2/radius 0 ^3)*radius 0 ^3 from
        (div_mul_cancel₀ _ (pow_ne_zero _ hr.ne')).symm).trans_le
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le h 3) (by positivity))
    exact hu.trans (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_left (by positivity : 0 ≤ 2 * bound 0)).trans
        (le_mul_of_one_le_right powerConstant_pos.le ht)) (by positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (exp_pos _).le)
  have hf := decay_power k ha hx
  have hg := decay (t := k) (by positivity) hy
  exact abs_le.mpr ⟨by linarith [pow_nonneg ha k,exp_pos (-(k*x))],
    by linarith [exp_pos (-(k*b)),exp_pos (-(k*x))]⟩


theorem third_moment (ht : 0 < t) (hx : 0 ≤ x) :
    t*x^3 * exp (-(t*x)) ≤ 27/t^2 := by
  have he := pow_le_pow_left₀ (by positivity : 0 ≤ t*x/3)
    ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp (t*x/3))) 3
  rw [← exp_nat_mul,Nat.cast_ofNat,show 3*(t*x/3) = t*x by ring] at he
  rw [exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) (by positivity)]
  linarith

theorem envelope (ht : 0 < t) (hx : 0 ≤ x) (hs : 0 ≤ a) :
    t*(max a x)^3 * exp (-(t*x)) ≤ 27/t^2 + t*a^3 := by
  rcases le_total a x with h|h
  · rw [max_eq_right h]
    exact (third_moment ht hx).trans (le_add_of_nonneg_right (by positivity))
  · rw [max_eq_left h]
    exact (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr
      (neg_nonpos.mpr (by positivity)))).trans (le_add_of_nonneg_left (by positivity))
end Quench.Potts.Cubic
end
