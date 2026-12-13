module

public import Quench.Three.Contour.HarmonicBox
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic.FieldSimp

/-!
# A harmonic weight for comparing a transfer with its generator
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.TraceBound

open Real Potts.HarmonicBox

variable {a Y : ℝ} {z : ℂ}

def window (a Y : ℝ) := box 0 a (-Y) Y

def frequency (Y : ℝ) := π/(2*Y)

def slope (a Y : ℝ) := frequency Y / sinh (frequency Y * a)

def weight (a Y : ℝ) (z : ℂ) :=
  Complex.sinh ((frequency Y:ℂ) * z) / (sinh (frequency Y * a):ℂ)

theorem freq_pos (hy : 0 < Y) : 0 < frequency Y := by unfold frequency; positivity

theorem freq_mul (hy : 0 < Y) : frequency Y * Y = π/2 := by unfold frequency; field_simp

theorem slope_pos (ha : 0 < a) (hy : 0 < Y) : 0 < slope a Y :=
  div_pos (freq_pos hy) (sinh_pos_iff.mpr (mul_pos (freq_pos hy) ha))

@[simp] theorem weight_zero (a Y : ℝ) : weight a Y 0 = 0 := by simp [weight]

theorem weight_diff (a Y : ℝ) : Differentiable ℂ (weight a Y) := by
  unfold weight
  fun_prop

theorem weight_deriv (a Y : ℝ) : HasDerivAt (weight a Y) (slope a Y:ℂ) 0 := by
  have hd := (hasDerivAt_id' (0:ℂ)).const_mul (frequency Y:ℂ)
  unfold weight
  simpa [slope,Function.comp_def] using
    ((Complex.hasDerivAt_sinh _).comp _ hd).div_const (sinh (frequency Y * a):ℂ)

theorem weight_re (a Y : ℝ) (z : ℂ) :
    (weight a Y z).re =
    sinh (frequency Y * z.re) * cos (frequency Y * z.im) / sinh (frequency Y * a) := by
  rw [weight,Complex.div_ofReal_re,Complex.sinh,Complex.div_ofNat_re,Complex.sub_re,
    Complex.exp_re,Complex.exp_re,Complex.neg_re,Complex.neg_im,cos_neg,sinh_eq (frequency Y * z.re)]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero,add_zero]
  ring

theorem weight_side (ha : 0 < a) (hy : 0 < Y) (hz : z ∈ frontier (window a Y)) :
    z ∈ window a Y ∧ ((weight a Y z).re = 0 ∨
      z.re = a ∧ 0 ≤ (weight a Y z).re ∧ (weight a Y z).re ≤ 1) := by
  obtain ⟨h,h₀|h₁|h₂|h₃⟩ := sides hz
  · exact ⟨h, Or.inl (by simp [weight_re,h₀])⟩
  · have hs := sinh_pos_iff.mpr (mul_pos (freq_pos hy) ha)
    have hc : 0 ≤ cos (frequency Y*z.im) := cos_nonneg_of_neg_pi_div_two_le_of_le
      (by linarith [mul_le_mul_of_nonneg_left h.2.2.1 (freq_pos hy).le,freq_mul hy])
      (by linarith [mul_le_mul_of_nonneg_left h.2.2.2 (freq_pos hy).le,freq_mul hy])
    refine ⟨h,Or.inr ⟨h₁,?_⟩⟩
    rw [weight_re,h₁,le_div_iff₀ hs,zero_mul,div_le_one hs]
    exact ⟨mul_nonneg hs.le hc,mul_le_of_le_one_right hs.le (cos_le_one _)⟩
  · exact ⟨h, Or.inl (by simp [weight_re,h₂,mul_neg,freq_mul hy])⟩
  · exact ⟨h, Or.inl (by simp [weight_re,h₃,freq_mul hy])⟩

end Quench.TraceBound
end
