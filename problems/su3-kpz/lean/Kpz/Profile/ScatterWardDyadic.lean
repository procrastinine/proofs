import Kpz.Profile.ScatterGapMass

/-!
# From the squared resolvent to the inverse moment

Successive differences of the resolvent at dyadic scales are
bounded by the corresponding positive squared resolvent. A
uniform estimate at every scale therefore costs one logarithm.
-/

noncomputable section

open Finset

namespace Kpz.Profile.Scatter.Ward

variable {x s C : ℝ}

def kernel (x J : ℝ) := (x^2 + J^2)⁻¹

lemma kernel_step (x : ℝ) (k : ℕ) :
    kernel x (2^k) - kernel x (2^(k+1)) ≤
      3 * ((2^k)^2 * (kernel x (2^k))^2) := by
  let J : ℝ := 2^k
  have hJ : 0 < J := by unfold J; positivity
  rw [pow_succ]
  change kernel x J - kernel x (J*2) ≤ 3 * (J^2 * (kernel x J)^2)
  unfold kernel
  field_simp
  nlinarith [show 0 ≤ J^4 by positivity]

lemma kernel_lower (hx : 1/2 ≤ |x|) : (x^2)⁻¹ ≤ 5 * kernel x 1 := by
  have he : 1/4 ≤ x^2 := by nlinarith [sq_abs x]
  unfold kernel
  have hp : 0 < x^2 := by linarith
  field_simp
  exact (div_le_iff₀ hp).mpr (by linarith)

lemma kernel_top {N : ℕ} (hs : 0 < s) (h : s ≤ 2^N) (x : ℝ) :
    kernel x (2^N) ≤ (s^2)⁻¹ := by
  unfold kernel
  exact one_div_le_one_div_of_le (by positivity : 0 < s^2)
    (le_add_of_nonneg_of_le (sq_nonneg x) (pow_le_pow_left₀ hs.le h 2)) |>.trans_eq
      (by rw [one_div]) |>.trans' (le_of_eq (by rw [one_div]))

lemma scalar_dyadic {N : ℕ} (hs : 0 < s) (h : s ≤ 2^N) (hx : 1/2 ≤ |x|) :
    (x^2)⁻¹ ≤ 5 * ((s^2)⁻¹ + ∑ k ∈ range N, 3 * ((2^k)^2 * (kernel x (2^k))^2)) := by
  have ht := sum_le_sum (s := range N) (fun k _ => kernel_step x k)
  rw [sum_range_sub' (fun k => kernel x (2^k)), pow_zero] at ht
  linarith only [kernel_top hs h x, kernel_lower hx, ht]

lemma dyadic {ι : Type} [Fintype ι] {f : ι → ℝ} {N : ℕ}
    (hs : 0 < s) (h : s ≤ 2^N) (hx : ∀ i, 1/2 ≤ |f i|)
    (he : ∀ J : ℝ, 1 ≤ J → (∑ i, J^2 * (kernel (f i) J)^2) ≤
      C * Fintype.card ι / s^2) :
    (∑ i, ((f i)^2)⁻¹) ≤ 5 * (1 + 3*C*N) * Fintype.card ι / s^2 := by
  refine (sum_le_sum fun i _ => scalar_dyadic hs h (hx i)).trans ?_
  rw [← Finset.mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_comm]
  have ht := sum_le_sum (s := range N) (fun k _ =>
    mul_le_mul_of_nonneg_left (he (2^k) (one_le_pow₀ (by norm_num))) (by norm_num : (0:ℝ) ≤ 3))
  rw [sum_const, card_range, nsmul_eq_mul] at ht
  simp only [← Finset.mul_sum] at ht ⊢
  refine (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) ht) (by norm_num : (0:ℝ) ≤ 5)).trans ?_
  exact le_of_eq (by ring)

lemma clog_upper {s : ℕ} (hs : 1 ≤ s) :
    (Nat.clog 2 s : ℝ) ≤ Real.log (2*s) / Real.log 2 := by
  have hp : (1:ℝ) ≤ s := by exact_mod_cast hs
  rw [← Real.natCeil_logb_natCast]
  push_cast
  refine (Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : (1:ℝ) < 2) hp)).le.trans ?_
  rw [Real.logb, Real.log_mul (by norm_num) (by linarith : (s:ℝ) ≠ 0)]
  have hh : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  exact le_of_eq (by field_simp; ring)

end Kpz.Profile.Scatter.Ward
