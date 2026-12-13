module

public import Quench.Potts.Analytic.SineContour

/-!
# Removing a sine zero and bounding division away from it
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Interpolation

open Real Set
open scoped ComplexConjugate

variable {a B T : ℝ} {z s : ℂ}

/-- Position of an interior test point, with a fixed horizontal margin. -/
structure Core (a T B : ℝ) (z : ℂ) : Prop where
  left : a + 1/16 ≤ z.re
  right : z.re ≤ a + 1 - 1/16
  level : |z.im| ≤ B
  height : B + 1 ≤ T

structure Edge (a T : ℝ) (s : ℂ) : Prop where
  mem : s ∈ slab a T
  boundary : s.re = a ∨ s.re = a + 1 ∨ |s.im| = T

namespace Core

variable (hz : Core a T B z)
include hz

theorem nonneg : 0 ≤ B := (abs_nonneg _).trans hz.level

theorem T_nonneg : 0 ≤ T := by linarith [hz.nonneg,hz.height]

theorem mem : z ∈ slab a T :=
  ⟨by linarith [hz.left],by linarith [hz.right],
    abs_le.mp (hz.level.trans (by linarith [hz.height]))⟩

theorem abs_sub (h : s ∈ slab a T) : |(s-z).re| ≤ 1-1/16 := by
  rw [Complex.sub_re,abs_le]
  constructor <;> linarith [h.1,h.2.1,hz.left,hz.right]

theorem diff (hy : |s.im| = T) : 1 ≤ |(s-z).im| := by
  rw [Complex.sub_im]
  linarith [abs_sub_abs_le_abs_sub s.im z.im,hz.height,hz.level]

theorem sin_edge (h : Edge a T s) :
    exp (π*|(s-z).im|) ≤ 10 * ‖stripSin (s-z)‖ := by
  rcases h.boundary with he|he|he
  · apply sin_gap _ (hz.abs_sub h.mem)
    rw [Complex.sub_re]
    linarith [neg_le_abs (s.re-z.re),hz.left]
  · apply sin_gap _ (hz.abs_sub h.mem)
    rw [Complex.sub_re]
    linarith [le_abs_self (s.re-z.re),hz.right]
  · linarith [sin_height (hz.diff he),norm_nonneg (stripSin (s-z))]

theorem ne (h : Edge a T s) : stripSin (s-z) ≠ 0 := by
  have he := hz.sin_edge h
  intro hu
  rw [hu,norm_zero] at he
  linarith [exp_pos (π*|(s-z).im|)]

theorem inv_le (h : Edge a T s) :
    ‖(stripSin (s-z))⁻¹‖ ≤ 10 * exp (π*B) / exp (π*|s.im|) := by
  rw [norm_inv,inv_eq_one_div,div_le_div_iff₀ (norm_pos_iff.mpr (hz.ne h)) (exp_pos _),one_mul]
  have hi : |s.im| ≤ |(s-z).im|+B := by
    rw [Complex.sub_im]
    linarith [abs_sub_abs_le_abs_sub s.im z.im,hz.level]
  apply le_trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hi pi_pos.le))
  rw [mul_add,exp_add]
  exact (mul_le_mul_of_nonneg_right (hz.sin_edge h) (exp_pos _).le).trans_eq (by ring)

theorem cot_error (hy : |s.im| = T) :
    exp (-(π*|(s-z).im|)) ≤ (1/2) * ‖stripSin (s-z)‖ := by
  have he : 3 ≤ exp (π*|(s-z).im|) := by
    have h := mul_le_mul two_le_pi (hz.diff hy) (by norm_num) pi_pos.le
    linarith [add_one_le_exp (π*|(s-z).im|)]
  rw [exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]
  nlinarith [sin_height (hz.diff hy)]

end Core

def divide (f : ℂ → ℂ) (z s : ℂ) :=
  dslope f z s / dslope (fun u => stripSin (u-z)) z s

variable {f : ℂ → ℂ}

theorem divide_value (hf : f z = 0) (hs : stripSin (s-z) ≠ 0) :
    divide f z s = f s / stripSin (s-z) := by
  have hn : s ≠ z := by rintro rfl; simp at hs
  rw [divide,dslope_of_ne _ hn,dslope_of_ne _ hn,slope_def_field,slope_def_field,
    hf,sub_self,stripSin_zero,sub_zero,sub_zero]
  exact div_div_div_cancel_right₀ (sub_ne_zero.mpr hn) _ _

theorem sine_analytic (z s : ℂ) : AnalyticAt ℂ (fun u => stripSin (u-z)) s := by
  apply Differentiable.analyticAt
  unfold stripSin
  fun_prop

theorem cosine_analytic (z s : ℂ) : AnalyticAt ℂ (fun u => stripCos (u-z)) s := by
  apply Differentiable.analyticAt
  unfold stripCos
  fun_prop

theorem divide_analytic (hf : AnalyticOnNhd ℂ f (slab a T)) (hz : Core a T B z) :
    AnalyticOnNhd ℂ (divide f z) (slab a T) := by
  intro w hw
  refine ((hf _ hw).dslope z).div ((sine_analytic z w).dslope z) ?_
  by_cases he : w = z
  · subst w
    have hd := (stripSin_deriv (z-z)).comp z (h := fun u => u-z) ((hasDerivAt_id' z).sub_const z)
    rw [dslope_same,show deriv (fun u => stripSin (u-z)) z =
      Complex.cos ((π:ℂ)*(z-z)) * π * 1 from hd.deriv]
    simp
  · rw [dslope_of_ne _ he,slope_def_field,sub_self,stripSin_zero,sub_zero]
    exact div_ne_zero (sin_ne (lt_of_le_of_lt (hz.abs_sub hw) (by norm_num))
      (sub_ne_zero.mpr he)) (sub_ne_zero.mpr he)

end Quench.Potts.Interpolation
end
