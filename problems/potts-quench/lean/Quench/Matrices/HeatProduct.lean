module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Quench.Potts.Generator

/-!
# Short positive steps and the heat operator

Two short steps with the same first variation give the same limiting
product. The proof uses a norm estimate for noncommuting powers and
applies to every complete unital real normed algebra.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Heat

open Filter Topology NormedSpace

variable {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A]

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
theorem power_bound (x y : A) {b : ℝ} (hb : 1 ≤ b) (hx : ‖x‖ ≤ b) (hy : ‖y‖ ≤ b)
    (n : ℕ) : ‖x ^ n - y ^ n‖ ≤ b ^ n * ((n : ℝ) * ‖x - y‖) := by
  have hp := zero_le_one.trans hb
  induction n with
  | zero => simp
  | succ n ih =>
    have hn := pow_nonneg hp n
    have hu : ‖x ^ n‖ ≤ b ^ n := (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hx n)
    calc
      _ = ‖x ^ n * (x - y) + (x ^ n - y ^ n) * y‖ := by
        rw [pow_succ, pow_succ, mul_sub, sub_mul, sub_add_sub_cancel]
      _ ≤ ‖x ^ n * (x - y)‖ + ‖(x ^ n - y ^ n) * y‖ := norm_add_le _ _
      _ ≤ b ^ n * ‖x - y‖ + (b ^ n * ((n : ℝ) * ‖x - y‖)) * b :=
        add_le_add ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hu (norm_nonneg _)))
          ((norm_mul_le _ _).trans (mul_le_mul ih hy (norm_nonneg _) (by positivity)))
      _ ≤ _ := by
        rw [pow_succ, Nat.cast_succ]
        have hk := mul_le_mul_of_nonneg_left hb (mul_nonneg hn (norm_nonneg (x - y)))
        linarith

omit [NormOneClass A] [CompleteSpace A] in
theorem sampled_slope {f : ℝ → A} {g : A} (hf : HasDerivAt f g 0) :
    Tendsto (fun n : ℕ => (n : ℝ) • (f (n : ℝ)⁻¹ - f 0)) atTop (𝓝 g) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[≠] (0 : ℝ)) :=
    (tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop).mono_right
      (nhdsWithin_mono _ fun _ hx => ne_of_gt hx)
  simpa only [Function.comp_def, slope_fun_def, sub_zero, inv_inv, vsub_eq_sub] using
    (hasDerivAt_iff_tendsto_slope.mp hf).comp ht

omit [NormOneClass A] [CompleteSpace A] in
theorem norm_scale {x : ℕ → A} {g : A}
    (hx : Tendsto (fun n : ℕ => (n : ℝ) • x n) atTop (𝓝 g)) :
    Tendsto (fun n : ℕ => (n : ℝ) * ‖x n‖) atTop (𝓝 ‖g‖) := by
  simpa only [norm_smul, Real.norm_natCast] using hx.norm

theorem product_limit {x : ℕ → A} {g : A}
    (hx : Tendsto (fun n : ℕ => (n : ℝ) • (x n - 1)) atTop (𝓝 g)) :
    Tendsto (fun n : ℕ => x n ^ n) atTop (𝓝 (exp g)) := by
  let y := fun n : ℕ => exp ((n : ℝ)⁻¹ • g)
  have hd : HasDerivAt (fun t : ℝ => exp (t • g)) g 0 := by
    simpa only [zero_smul, exp_zero, one_mul] using hasDerivAt_exp_smul_const g (0 : ℝ)
  have hy : Tendsto (fun n : ℕ => (n : ℝ) • (y n - 1)) atTop (𝓝 g) := by
    simpa only [y, zero_smul, exp_zero] using sampled_slope hd
  have h₀ : Tendsto (fun n : ℕ => (n : ℝ) * ‖x n - y n‖) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => (n : ℝ) • (x n - y n)) atTop (𝓝 0) := by
      simpa only [← smul_sub, sub_sub_sub_cancel_right, sub_self] using hx.sub hy
    simpa only [norm_zero] using norm_scale ht
  let d := fun n : ℕ => ‖x n - 1‖ + ‖y n - 1‖
  have h₁ : Tendsto (fun n : ℕ => (n : ℝ) * d n) atTop (𝓝 (‖g‖ + ‖g‖)) := by
    simpa only [d, mul_add] using (norm_scale hx).add (norm_scale hy)
  have h₂ := (Real.tendsto_one_add_pow_exp_of_tendsto h₁).mul h₀
  rw [mul_zero] at h₂
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₂
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hne : (n : ℝ) ≠ 0 := by positivity
  have he : y n ^ n = exp g := by
    let +nondep : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
    dsimp only [y]
    rw [← exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hne, one_smul]
  have hbound (a : A) : ‖a‖ ≤ 1 + ‖a - 1‖ := by
    have h := norm_add_le (a - 1) 1
    rw [sub_add_cancel, norm_one] at h
    simpa only [add_comm] using h
  rw [dist_eq_norm, ← he]
  exact power_bound _ _ (le_add_of_nonneg_right (show 0 ≤ d n from
      add_nonneg (norm_nonneg _) (norm_nonneg _)))
    ((hbound _).trans (add_le_add_right (le_add_of_nonneg_right (norm_nonneg _)) _))
    ((hbound _).trans (add_le_add_right (le_add_of_nonneg_left (norm_nonneg _)) _)) n

open scoped Matrix.Norms.Operator
variable {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]

theorem matrix_limit {f : ℝ → Matrix J J ℝ} {g : Matrix J J ℝ} (h₀ : f 0 = 1)
    (hd : ∀ i j, HasDerivAt (fun u => f u i j) (g i j) 0) (t : ℝ) :
    Tendsto (fun n : ℕ => f (t / n) ^ n) atTop (𝓝 (exp (t • g))) := by
  refine product_limit (x := fun n => f (t / (n : ℝ))) (g := t • g) ?_
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  have h₁ : HasDerivAt (fun u : ℝ => f (t * u) i j) (g i j * t) 0 := by
    have h := (hasDerivAt_id' (0 : ℝ)).const_mul t
    rw [mul_one] at h
    exact HasDerivAt.comp 0 (by simpa only [mul_zero] using hd i j) h
  simpa only [mul_zero, h₀, Matrix.smul_apply, Matrix.sub_apply, div_eq_mul_inv,
    smul_eq_mul, mul_comm t (g i j)] using sampled_slope h₁

end Quench.Heat
