module

public import Quench.Kubo.TraceFactor
public import Quench.Kubo.TraceDeriv

/-!
# Trace estimate for the exponential of two noncommuting Hermitian terms

The coefficients can be complex. Their real parts are nonnegative
and sum to one. Approximation by products reduces the estimate to
trace Hölder, with no constant depending on the matrix size.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Kubo

open Matrix NormedSpace Protocol
open scoped Matrix.Norms.Operator
open scoped Classical

variable {I : Type*} [Fintype I] [DecidableEq I]
  {X Y : Matrix I I ℂ} {A B : ℝ} {z w : ℂ}

local notation "V" => EuclideanSpace ℂ I

theorem matrix_factor_mul {r s : ℝ} (h : TraceBound (toEuclideanLin X) r A)
    (g : TraceBound (toEuclideanLin Y) s B) :
    TraceBound (toEuclideanLin (X*Y)) (r+s) (A*B) := by
  rw [toEuclideanLin,toLpLin_mul 2 2 2]
  exact h.mul g

theorem matrix_factor_pow {r s : ℝ} (h : TraceBound (toEuclideanLin X) r (Real.exp s)) (n : ℕ) :
    TraceBound (toEuclideanLin (X^n)) (n*r) (Real.exp (n*s)) := by
  induction n with
  | zero =>
    rw [pow_zero,Nat.cast_zero,zero_mul,zero_mul,Real.exp_zero,
      toEuclideanLin_eq_toLin_orthonormal,toLin_one]
    exact TraceBound.one
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul,add_mul,one_mul,Real.exp_add]
    exact matrix_factor_mul ih h

theorem trace_product (hX : X.IsHermitian) (hY : Y.IsHermitian) (ha : 0 < A) (hb : 0 < B)
    (hx : (trace (exp X)).re ≤ A) (hy : (trace (exp Y)).re ≤ B)
    (hz : 0 ≤ z.re) (hw : 0 ≤ w.re) (hs : z.re+w.re = 1)
    {n : ℕ} (hn : 0 < n) :
    ‖trace ((exp ((n:ℝ)⁻¹ • z • X) * exp ((n:ℝ)⁻¹ • w • Y))^n)‖ ≤
      Real.exp (Real.log A*z.re + Real.log B*w.re) := by
  let a := (n:ℝ)⁻¹
  have h₀ : 0 < a := by unfold a;positivity
  have he (z : ℂ) : ((a:ℂ)*z).re = a*z.re := by simp
  have hu (z : ℂ) (Z : Matrix I I ℂ) : a • z • Z = ((a:ℂ)*z) • Z := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ),smul_smul];rfl
  have h₁ := trace_gibbs_factor hX ha hx
    (show 0 ≤ ((a:ℂ)*z).re by rw [he]; positivity)
  have h₂ := trace_gibbs_factor hY hb hy
    (show 0 ≤ ((a:ℂ)*w).re by rw [he]; positivity)
  rw [← hu,he] at h₁ h₂
  have h₃ := matrix_factor_mul h₁ h₂
  rw [← Real.exp_add,← mul_add,hs,mul_one] at h₃
  have h₄ := matrix_factor_pow h₃ n
  rw [show (n:ℝ)*a = 1 from mul_inv_cancel₀ (by positivity),
    show (n:ℝ)*(Real.log A*(a*z.re)+Real.log B*(a*w.re)) =
      Real.log A*z.re+Real.log B*w.re by unfold a;field_simp] at h₄
  exact trace_matrix_bound h₄

variable [Nonempty I]

theorem exp_product_limit (X Y : Matrix I I ℂ) :
    Tendsto (fun n : ℕ => (exp ((n:ℝ)⁻¹ • X) * exp ((n:ℝ)⁻¹ • Y))^n)
      atTop (𝓝 (exp (X+Y))) := by
  have h : HasDerivAt (fun t : ℝ => exp (t • X) * exp (t • Y)) (X+Y) 0 := by
    simpa only [zero_smul,exp_zero,mul_one,one_mul] using!
      (hasDerivAt_exp_smul_const X (0:ℝ)).mul (hasDerivAt_exp_smul_const Y (0:ℝ))
  apply Heat.product_limit
  simpa only [zero_smul,exp_zero,one_mul] using Heat.sampled_slope h

theorem trace_exp_pair (hX : X.IsHermitian) (hY : Y.IsHermitian) (ha : 0 < A) (hb : 0 < B)
    (hx : (trace (exp X)).re ≤ A) (hy : (trace (exp Y)).re ≤ B)
    (hz : 0 ≤ z.re) (hw : 0 ≤ w.re) (hs : z.re+w.re = 1) :
    ‖trace (exp (z • X + w • Y))‖ ≤ Real.exp (Real.log A*z.re + Real.log B*w.re) := by
  let tr := (traceLinearMap I ℂ ℂ).toContinuousLinearMap
  have ht := (tr.continuous.continuousAt.tendsto.comp
    (exp_product_limit (z • X) (w • Y))).norm
  exact le_of_tendsto ht ((eventually_gt_atTop 0).mono fun _ hn =>
    trace_product hX hY ha hb hx hy hz hw hs hn)

end Quench.Potts.Kubo
end
