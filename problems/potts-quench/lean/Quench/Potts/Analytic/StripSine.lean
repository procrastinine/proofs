module

public import Quench.Potts.Analytic.UnitaryCell
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Complex sines on the inversion strip

A single numerator covers both the trigonometric family and the rational
four-colour limit.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Inversion

open Real

/-- Closed strip. -/
def strip : Set ℂ := {z | |z.re| ≤ 1/2}

variable {z : ℂ} {l : ℝ}

theorem strip_mem {z : ℂ} : z ∈ strip ↔ -(1/2 : ℝ) ≤ z.re ∧ z.re ≤ 1/2 :=
  by simp only [strip, Set.mem_ofPred_eq, abs_le]

theorem strip_neg (hz : z ∈ strip) : -z ∈ strip := by
  simpa [strip] using hz

theorem sin_norm (z : ℂ) :
    ‖Complex.sin z‖^2 = sin z.re ^ 2 + sinh z.im ^ 2 := by
  conv_lhs => rw [← Complex.re_add_im z, Complex.sin_add_mul_I, Complex.sq_norm,
    Complex.normSq_apply]
  simp [Complex.sin_ofReal_re, Complex.cos_ofReal_re, Complex.sinh_ofReal_re]
  linear_combination (sin z.re)^2 * cosh_sq z.im + (sinh z.im)^2 * sin_sq_add_cos_sq z.re

theorem cos_norm (z : ℂ) :
    ‖Complex.cos z‖^2 = cos z.re ^ 2 + sinh z.im ^ 2 := by
  conv_lhs => rw [← Complex.re_add_im z, Complex.cos_add_mul_I, Complex.sq_norm,
    Complex.normSq_apply]
  simp [Complex.sin_ofReal_re, Complex.cos_ofReal_re, Complex.sinh_ofReal_re]
  linear_combination (cos z.re)^2 * cosh_sq z.im + (sinh z.im)^2 * sin_sq_add_cos_sq z.re

theorem sin_nonzero (h₁ : 0 < z.re) (h₂ : z.re < π) : Complex.sin z ≠ 0 := by
  intro h
  have hh := sin_norm z
  rw [h, norm_zero, zero_pow (by decide)] at hh
  nlinarith [sin_pos_of_pos_of_lt_pi h₁ h₂, sq_nonneg (sinh z.im)]

theorem sin_difference (x y : ℝ) :
    sin x ^ 2 - sin y ^ 2 = sin (x+y) * sin (x-y) := by
  rw [sin_add, sin_sub]
  linear_combination sin y ^ 2 * sin_sq_add_cos_sq x - sin x ^ 2 * sin_sq_add_cos_sq y

/-- The normalization cancels in the ratio. -/
def wave (l : ℝ) (z : ℂ) := if l = 0 then z else Complex.sin (l*z)

@[simp] theorem wave_neg (l : ℝ) (z : ℂ) : wave l (-z) = -wave l z := by
  unfold wave
  split <;> simp

@[simp] theorem wave_zero (l : ℝ) : wave l 0 = 0 := by simp [wave]

theorem wave_recursion (l : ℝ) (z : ℂ) :
    wave l (1+z) = wave l (1-z) + 2 * (cos l : ℂ) * wave l z := by
  by_cases hl : l = 0
  · subst l
    simp [wave]
    ring
  · simp only [wave, ite_eq_right hl, mul_add, mul_sub, mul_one, Complex.sin_add, Complex.sin_sub,
      Complex.ofReal_cos]
    ring

theorem wave_ne (hl : 0 ≤ l) (hl' : l < π/2) (hz : z ∈ strip) : wave l (1-z) ≠ 0 := by
  obtain ⟨hz₁,hz₂⟩ := strip_mem.mp hz
  unfold wave
  split
  · intro h
    have he := congrArg Complex.re h
    simp at he
    linarith
  · rename_i h
    apply sin_nonzero <;> simp <;> nlinarith [lt_of_le_of_ne hl (Ne.symm h)]

theorem wave_le (hl : 0 ≤ l) (hl' : l < π/2) (hz : z ∈ strip) :
    ‖wave l z‖ ≤ ‖wave l (1-z)‖ := by
  obtain ⟨hz₁,hz₂⟩ := strip_mem.mp hz
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  unfold wave
  split
  · simp [Complex.sq_norm, Complex.normSq_apply]
    linarith
  · rw [sin_norm, sin_norm]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, zero_mul,
      zero_sub, add_zero, mul_neg, sinh_neg, neg_sq, neg_zero, sub_zero, add_le_add_iff_right]
    rw [← sub_nonneg, sin_difference, show l*(1-z.re)+l*z.re = l by ring]
    exact mul_nonneg (sin_nonneg_of_nonneg_of_le_pi hl (by linarith))
      (sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith))

theorem wave_edge (l : ℝ) (hz : z.re = 1/2) : ‖wave l z‖ = ‖wave l (1-z)‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  unfold wave
  split
  · simp [Complex.sq_norm, Complex.normSq_apply, hz]
    ring
  · simp [sin_norm, hz, show (1:ℝ) - 2⁻¹ = 2⁻¹ by norm_num]


theorem wave_diff (l : ℝ) : Differentiable ℂ (wave l) := by
  by_cases hl : l = 0
  · unfold wave
    simp only [ite_eq_left hl]
    exact differentiable_id
  · unfold wave
    simp only [ite_eq_right hl]
    fun_prop

/-- Analytic continuation of the weight in the physical transfer. -/
def weight (l : ℝ) (z : ℂ) : ℂ :=
  wave l z / (2 * (cos l : ℂ) * wave l (1-z))

theorem weight_real (l x : ℝ) : weight l x = (angle l x : ℂ) := by
  by_cases hl : l = 0 <;> simp [angle, weight, wave, hl]

theorem cos_pos (hl : 0 ≤ l) (hl' : l < π/2) : 0 < cos l :=
  cos_pos_of_mem_Ioo ⟨by linarith, hl'⟩

theorem weight_denom (hl : 0 ≤ l) (hl' : l < π/2) (hz : z ∈ strip) :
    2 * (cos l : ℂ) * wave l (1-z) ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (cos_pos hl hl').ne'))
    (wave_ne hl hl' hz)

theorem weight_diff (hl : 0 ≤ l) (hl' : l < π/2) (hz : z ∈ strip) :
    DifferentiableAt ℂ (weight l) z := by
  exact (wave_diff l z).div (differentiableAt_const _ |>.mul <|
    (wave_diff l).differentiableAt.comp z (differentiableAt_const _ |>.sub differentiableAt_id))
    (weight_denom hl hl' hz)

theorem weight_norm (hl : 0 ≤ l) (hl' : l < π/2) (hz : z ∈ strip) :
    2 * cos l * ‖weight l z‖ ≤ 1 := by
  have hc := cos_pos hl hl'
  have hd := norm_pos_iff.mpr (wave_ne hl hl' hz)
  rw [weight, norm_div, norm_mul, norm_mul, Complex.norm_of_nonneg hc.le, show ‖(2:ℂ)‖ = 2 by simp,
    ← mul_div_assoc, div_le_iff₀ (by positivity), one_mul]
  exact mul_le_mul_of_nonneg_left (wave_le hl hl' hz) (by positivity)

theorem weight_edge (hl : 0 ≤ l) (hl' : l < π/2) (hz : z.re = 1/2) :
    2 * cos l * ‖weight l z‖ = 1 := by
  have hc := cos_pos hl hl'
  have hd := norm_pos_iff.mpr (wave_ne hl hl' (z := z) (strip_mem.mpr ⟨by linarith,hz.le⟩))
  rw [weight, norm_div, norm_mul, norm_mul, Complex.norm_of_nonneg hc.le, show ‖(2:ℂ)‖ = 2 by simp,
    ← mul_div_assoc, wave_edge l hz, div_self (by positivity)]

theorem inversion (hl : 0 ≤ l) (hl' : l < π/2) (hz : z ∈ strip) :
    weight l (-z) + weight l z =
      -(2 * (cos l : ℂ))^2 * weight l (-z) * weight l z := by
  have ha := wave_ne hl hl' hz
  have hb := wave_ne hl hl' (strip_neg hz)
  have hc := Complex.ofReal_ne_zero.mpr (cos_pos hl hl').ne'
  unfold weight
  rw [wave_neg]
  field_simp
  rw [sub_neg_eq_add, wave_recursion]
  ring
end Quench.Potts.Inversion
end
