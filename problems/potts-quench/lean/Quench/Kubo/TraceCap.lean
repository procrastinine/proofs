module

public import Quench.Kubo.TraceProduct
public import Mathlib.Analysis.Convex.Combination

/-!
# From real partition bounds to a complex bidisc

The trace exponential has convex sublevel sets on Hermitian matrices.
An imaginary perturbation cannot increase the norm above the real
partition bound. Consequently two directions controlled on real
segments can be combined with independent complex coefficients.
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

variable [Nonempty I] {R : ℝ} {D : Matrix I I ℂ}

def traceCap (I : Type*) [Fintype I] [DecidableEq I] (A : ℝ) :=
  {X : Matrix I I ℂ | X.IsHermitian ∧ (trace (exp X)).re ≤ A}

theorem traceCap_convex (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I] (ha : 0 < A) :
    Convex ℝ (traceCap I A) := by
  intro X hx Y hy a b h₁ h₂ h
  refine ⟨(hx.1.smul (by rfl : IsSelfAdjoint a)).add (hy.1.smul (by rfl : IsSelfAdjoint b)),?_⟩
  have hh := trace_exp_pair hx.1 hy.1 ha ha hx.2 hy.2
    (z := ↑a) (w := ↑b) h₁ h₂ h
  rw [← mul_add,Complex.ofReal_re,Complex.ofReal_re,h,mul_one,Real.exp_log ha] at hh
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) a,
    RCLike.real_smul_eq_coe_smul (K := ℂ) b]
  exact (Complex.re_le_norm _).trans hh

theorem trace_oscillation (ha : 0 < A) (hx : X ∈ traceCap I A) (hy : Y.IsHermitian) :
    ‖trace (exp (X + Complex.I • Y))‖ ≤ A := by
  have hb : 0 < ‖trace (exp Y)‖ + 1 := by positivity
  have hh := trace_exp_pair hx.1 hy ha hb hx.2
    ((Complex.re_le_norm _).trans (le_add_of_nonneg_right zero_le_one))
    (z := 1) (w := Complex.I) (by simp) (by simp) (by simp)
  simpa only [one_smul,Complex.one_re,Complex.I_re,mul_zero,mul_one,add_zero,Real.exp_log ha] using hh

def BoundedTilt (A : ℝ) (X Y : Matrix I I ℂ) (R : ℝ) : Prop :=
  Y.IsHermitian ∧ ∀ t : ℝ, |t| ≤ R → X + t • Y ∈ traceCap I A

omit [Fintype I] [DecidableEq I] [Nonempty I] in
theorem decompose_complex (z : ℂ) (X : Matrix I I ℂ) :
    z • X = z.re • X + Complex.I • z.im • X := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) z.re,
    RCLike.real_smul_eq_coe_smul (K := ℂ) z.im,smul_smul,← add_smul]
  congr 1
  change z = (z.re:ℂ) + Complex.I * z.im
  rw [mul_comm,Complex.re_add_im]

theorem BoundedTilt.disc (h : BoundedTilt A X Y R) (ha : 0 < A) (hz : ‖z‖ ≤ R) :
    ‖trace (exp (X + z • Y))‖ ≤ A := by
  rw [decompose_complex,← add_assoc]
  exact trace_oscillation ha (h.2 _ ((Complex.abs_re_le_norm _).trans hz))
    (h.1.smul (by rfl : IsSelfAdjoint z.im))

theorem BoundedTilt.bidisc (h : BoundedTilt A X Y R) (hd : BoundedTilt A X D R)
    (ha : 0 < A) (hz : ‖z‖ ≤ R/2) (hw : ‖w‖ ≤ R/2) :
    ‖trace (exp (X + z • Y + w • D))‖ ≤ A := by
  have h₁ := h.2 (2*z.re) (by rw [abs_mul,abs_of_pos zero_lt_two];linarith [Complex.abs_re_le_norm z])
  have h₂ := hd.2 (2*w.re) (by rw [abs_mul,abs_of_pos zero_lt_two];linarith [Complex.abs_re_le_norm w])
  have h₃ : X + z.re • Y + w.re • D ∈ traceCap I A := by
    have hh := traceCap_convex I ha h₁ h₂ (a := 1/2) (b := 1/2)
      (by norm_num) (by norm_num) (by norm_num)
    convert hh using 1
    module
  have h₄ : (z.im • Y + w.im • D).IsHermitian :=
    (h.1.smul (by rfl : IsSelfAdjoint z.im)).add (hd.1.smul (by rfl : IsSelfAdjoint w.im))
  have hh := trace_oscillation ha h₃ h₄
  rw [decompose_complex z,decompose_complex w,
    show X + (z.re • Y + Complex.I • z.im • Y) + (w.re • D + Complex.I • w.im • D) =
      X + z.re • Y + w.re • D + Complex.I • (z.im • Y + w.im • D) by rw [smul_add];abel]
  exact hh

end Quench.Potts.Kubo
end
