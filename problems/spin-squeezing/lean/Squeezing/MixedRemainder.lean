module

public import Squeezing.MixedCovariance

@[expose] public section

/-!
# Cancellation in the mixed-state determinant

Expanding the two correlations separately to the first nonvanishing
order leaves a cubic polynomial in $\sin^2\mu$. We retain explicit
bounds on both binomial remainders so that the estimate can also be
used at finite size.
-/

noncomputable section
namespace Squeezing.Mixed

open OAT

def error₂ (n : ℕ) (x : ℝ) :=
  1-(1-x)^n - n*x + (n:ℝ)*(n-1)/2*x^2

def error₃ (n : ℕ) (x : ℝ) :=
  error₂ n x - (n:ℝ)*(n-1)*(n-2)/6*x^3

theorem quadratic_remainder (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) :
    |error₂ n x| ≤ (n:ℝ)^3*x^3 := by
  induction n with
  | zero => simp [error₂]
  | succ n ih =>
    have he : error₂ (n+1) x =
        (1-x)*error₂ n x + (n:ℝ)*(n-1)/2*x^3 := by
      unfold error₂
      rw [pow_succ,Nat.cast_succ]
      ring
    have hc : 0 ≤ (n:ℝ)*(n-1)/2 := by
      cases n with
      | zero => simp
      | succ n => rw [Nat.cast_succ,add_sub_cancel_right]; positivity
    rw [he,Nat.cast_succ]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr h1),abs_of_nonneg
      (mul_nonneg hc (pow_nonneg hx 3))]
    apply (add_le_add_left (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hx])) _).trans
    apply (add_le_add_left ih _).trans
    have hs : 0 ≤ (5*(n:ℝ)^2+7*n+2)*x^3 := by positivity
    linarith only [hs]

theorem cubic_remainder (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) :
    |error₃ n x| ≤ (n:ℝ)^4*x^4 := by
  induction n with
  | zero => simp [error₃,error₂]
  | succ n ih =>
    have he : error₃ (n+1) x =
        (1-x)*error₃ n x - (n:ℝ)*(n-1)*(n-2)/6*x^4 := by
      unfold error₃ error₂
      rw [pow_succ,Nat.cast_succ]
      ring
    have hc : 0 ≤ (n:ℝ)*(n-1)*(n-2)/6 := by
      rcases n with _|_|n
      · simp
      · norm_num
      · have hh : 2 ≤ ((n+2:ℕ):ℝ) := by push_cast; linarith
        exact div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith))
          (by linarith)) (by norm_num)
    rw [he,Nat.cast_succ]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr h1),abs_of_nonneg
      (mul_nonneg hc (pow_nonneg hx 4))]
    apply (add_le_add_left (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hx])) _).trans
    apply (add_le_add_left ih _).trans
    have hs : 0 ≤ (23*(n:ℝ)^3+39*n^2+22*n+6)*x^4 := by positivity
    linarith only [hs]

def leading (n : ℕ) (x : ℝ) :=
  ((n:ℝ)+1)*(-x + 2*n*x^2 + (n:ℝ)*(n-1)*(n-11)/6*x^3)

theorem cancellation (n : ℕ) (p μ : ℝ) :
    determinant n p μ - (1+p^2*leading n (Real.sin μ^2)) =
      p^2 * ((n:ℝ)+1) * (error₃ n (2*Real.sin μ^2)/2 +
        ((n:ℝ)+1)*Real.sin μ^2*error₂ n (Real.sin μ^2)) := by
  have hd : Real.cos (2*μ) = 1-2*Real.sin μ^2 := by
    rw [Real.cos_two_mul',Real.cos_sq']
    ring
  unfold determinant excess shear leading error₃ error₂
  rw [mul_pow,←pow_mul,Nat.mul_comm n 2,pow_mul,Real.cos_sq',hd]
  ring

theorem determinant_bound (n : ℕ) (p μ : ℝ) (hs : 2*Real.sin μ^2 ≤ 1) :
    |determinant n p μ - (1+p^2*leading n (Real.sin μ^2))| ≤
      9*p^2*particles n^5*Real.sin μ^8 := by
  have hn : (n:ℝ) ≤ particles n := by unfold particles; linarith
  have hn' : (n:ℝ)+1 ≤ particles n := by unfold particles; linarith
  rw [cancellation,abs_mul,abs_of_nonneg (by positivity : 0 ≤ p^2*((n:ℝ)+1))]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hn' (sq_nonneg p))
    (abs_add_le _ _) (abs_nonneg _) (by unfold particles; positivity)).trans
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_mul,abs_of_nonneg
    (by positivity : 0 ≤ ((n:ℝ)+1)*Real.sin μ^2)]
  have h₃ := (cubic_remainder n (by positivity) hs).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hn 4) (by positivity))
  have h₂ := (quadratic_remainder n (sq_nonneg (Real.sin μ)) (by linarith only [hs])).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hn 3) (by positivity))
  apply (mul_le_mul_of_nonneg_left (add_le_add
    (div_le_div_of_nonneg_right h₃ (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul (mul_le_mul_of_nonneg_right hn' (sq_nonneg _)) h₂ (abs_nonneg _)
      (by unfold particles; positivity))) (by unfold particles; positivity)).trans_eq
  ring

end Squeezing.Mixed
