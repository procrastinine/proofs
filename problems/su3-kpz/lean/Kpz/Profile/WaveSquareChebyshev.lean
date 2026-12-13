module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Topology.Algebra.Polynomial

/-!
# A local polynomial estimate at the centre of an interval

For the Chebyshev measure on [−1,1], the kernel at zero satisfies
x Kₙ(x) = (−1)ⁿ T₂ₙ₊₁(x). Consequently it kills all positive powers
through degree 2n. Inserting a factor 1−x² costs two degrees but removes
the endpoint singularity of the measure.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory Polynomial.Chebyshev

namespace Kpz.Profile.UniformColour.Certificate.Square.Centre

private def kernel : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n+1, x => kernel n x + 2*(-1:ℝ)^(n+1) * (T ℝ (2*n+2)).eval x

private lemma continuous (n : ℕ) : Continuous (kernel n) := by
  induction n with
  | zero => simp only [kernel]; fun_prop
  | succ n ih =>
    change Continuous (fun x => kernel n x + 2*(-1:ℝ)^(n+1) * (T ℝ (2*n+2)).eval x)
    fun_prop

private lemma size {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) (n : ℕ) :
    |kernel n x| ≤ 2*n+1 := by
  induction n with
  | zero => norm_num [kernel]
  | succ n ih =>
    have ht : |(T ℝ (2*n+2)).eval x| ≤ 1 := by
      rw [← Real.cos_arccos hx.1 hx.2,T_real_cos]
      exact Real.abs_cos_le_one _
    rw [kernel]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,abs_of_pos (by norm_num : (0:ℝ)<2),
      Nat.cast_succ]
    linarith only [ih,ht]

private lemma recurrence (n : ℤ) (x : ℝ) :
    (T ℝ (n+1)).eval x + (T ℝ (n-1)).eval x = 2*x * (T ℝ n).eval x := by
  rw [T_add_one]
  simp only [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_ofNat,
    Polynomial.eval_X,sub_add_cancel]

private lemma high (n : ℕ) (x : ℝ) :
    x * kernel n x = (-1:ℝ)^n * (T ℝ (2*n+1)).eval x := by
  induction n with
  | zero => simp [kernel]
  | succ n ih =>
    have he := recurrence (2*n+2) x
    rw [show (2:ℤ)*n+2-1 = 2*n+1 by ring] at he
    rw [kernel,mul_add,ih,Nat.cast_succ,show (2:ℤ)*(n+1)+1 = 2*n+2+1 by ring,pow_succ]
    linear_combination (-1:ℝ)^n * he

private lemma kill (k : ℕ) (n : ℤ) (h : k < n) :
    (∫ x, x^k * (T ℝ n).eval x ∂measureT) = 0 := by
  induction k generalizing n with
  | zero =>
    simp only [pow_zero,one_mul]
    exact integral_eval_T_real_measureT_of_ne_zero (by omega)
  | succ k ih =>
    have hp := ih (n+1) (by omega)
    have hm := ih (n-1) (by omega)
    have he (x : ℝ) : x^(k+1)*(T ℝ n).eval x =
        (x^k * (T ℝ (n+1)).eval x + x^k * (T ℝ (n-1)).eval x)/2 := by
      rw [← mul_add,recurrence,pow_succ]; ring
    simp_rw [he]
    rw [integral_div,integral_add (integrable_measureT (by fun_prop))
      (integrable_measureT (by fun_prop)),hp,hm]
    norm_num

private lemma mean (n : ℕ) : (∫ x, kernel n x ∂measureT) = π := by
  induction n with
  | zero =>
    simpa [kernel] using integral_eval_T_real_measureT_zero
  | succ n ih =>
    simp only [kernel]
    rw [integral_add (integrable_measureT (continuous n).continuousOn)
      (integrable_measureT (by fun_prop)),integral_const_mul,ih,
      integral_eval_T_real_measureT_of_ne_zero (by omega)]
    ring

private lemma vanish {n k : ℕ} (h : k ≤ 2*n) :
    (∫ x, kernel n x * x^(k+1) ∂measureT) = 0 := by
  have he (x : ℝ) : kernel n x * x^(k+1) =
      (-1:ℝ)^n * (x^k * (T ℝ (2*n+1)).eval x) := by
    rw [pow_succ]; linear_combination x^k * high n x
  simp_rw [he]
  rw [integral_const_mul,kill k _ (by omega),mul_zero]

private lemma moment {n k : ℕ} (h : k < 2*n) :
    (∫ x, kernel n x * (1-x^2) * x^k ∂measureT) = if k=0 then π else 0 := by
  have he (x : ℝ) : kernel n x * (1-x^2) * x^k =
      kernel n x * x^k - kernel n x * x^(k+1+1) := by ring
  have hc := continuous n
  simp_rw [he]
  rw [integral_sub (integrable_measureT (by fun_prop)) (integrable_measureT (by fun_prop)),
    vanish (k:=k+1) (by omega),sub_zero]
  cases k with
  | zero => simpa using mean n
  | succ k => simpa only [Nat.succ_ne_zero,ite_false] using vanish (n:=n) (k:=k) (by omega)

/-- A real polynomial parameter acts on complex coefficients by real scaling. -/
def truncation (c : ℕ → ℂ) (n : ℕ) (x : ℝ) : ℂ := ∑ k ∈ Finset.range (2*n), x^k • c k

private lemma reproduce {n : ℕ} (hn : 0 < n) (c : ℕ → ℂ) :
    (∫ x, (kernel n x * (1-x^2)) • truncation c n x ∂measureT) = π • c 0 := by
  have hc := continuous n
  simp only [truncation,Finset.smul_sum,smul_smul]
  rw [integral_finsetSum]
  · simp_rw [integral_smul_const]
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
    · rw [moment (n:=n) (k:=0) (by omega)]
      simp
    intro k hk hk'
    simp [moment (Finset.mem_range.mp hk),hk']
  intro k _
  exact (integrable_measureT (by fun_prop)).smul_const _

private lemma weight {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    |1-x^2| * √(1-x^2)⁻¹ ≤ 1 := by
  have he : 0 ≤ 1-x^2 := by nlinarith only [hx.1,hx.2]
  rw [abs_of_nonneg he,Real.sqrt_inv]
  rcases he.eq_or_lt with h|h
  · rw [← h,zero_mul]; norm_num
  rw [← div_eq_mul_inv,div_le_iff₀ (Real.sqrt_pos_of_pos h),one_mul,Real.le_sqrt he he]
  nlinarith only [he,sq_nonneg x]

theorem estimate {n : ℕ} (hn : 0 < n) (c : ℕ → ℂ) :
    π * ‖c 0‖ ≤ (2*n + 1) * ∫ x in (-1:ℝ)..1, ‖truncation c n x‖ := by
  have hc : Continuous (truncation c n) := by unfold truncation; fun_prop
  rw [← Real.norm_of_nonneg Real.pi_pos.le, ← norm_smul, ← reproduce hn c]
  apply (norm_integral_le_integral_norm _).trans
  rw [integral_measureT, ← intervalIntegral.integral_const_mul]
  have hk := continuous n
  apply intervalIntegral.integral_mono_on (by norm_num)
  · apply intervalIntegrable_sqrt_one_sub_sq_inv.continuousOn_mul
    fun_prop
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  intro x hx
  rw [norm_smul,Real.norm_eq_abs,abs_mul]
  calc
    _ = |kernel n x| * (|1-x^2| * √(1-x^2)⁻¹) * ‖truncation c n x‖ := by ring
    _ ≤ (2*n+1) * 1 * ‖truncation c n x‖ := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul (size hx n) (weight hx)
        (by positivity) (by positivity)) (norm_nonneg _)
    _ = _ := by ring

end Kpz.Profile.UniformColour.Certificate.Square.Centre
