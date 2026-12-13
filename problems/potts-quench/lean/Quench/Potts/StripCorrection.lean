module

public import Quench.Potts.Analytic.InversionCost

/-!
# An explicit holomorphic correction on the propagation strip

On the imaginary axis the real part of this function is the rational
bound for the logarithmic inversion error. Its inward derivative at
zero is proportional to the reciprocal circumference.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Real

def band : Set ℂ := Complex.re ⁻¹' Set.Icc 0 1

def reflect (z : ℂ) := 1 - star z

def stripSin (z : ℂ) := Complex.sin ((π:ℂ)*z)

def correction (C : Type*) [Fintype C] (n : ℕ) (z : ℂ) :=
  (↑((q C-1)/2:ℝ) : ℂ) * (stripSin z / (↑(2*(n:ℝ))+stripSin z))

variable {C : Type*} [Fintype C] [Nonempty C] {n : ℕ} {z : ℂ}

theorem stripSin_parts (z : ℂ) :
    stripSin z = (sin (π*z.re) * cosh (π*z.im) : ℝ) +
      (↑(cos (π*z.re) * sinh (π*z.im)) : ℂ) * Complex.I := by
  have he : (π:ℂ)*z = ↑(π*z.re)+(↑(π*z.im) : ℂ)*Complex.I := by
    apply Complex.ext <;> simp
  rw [stripSin, he, Complex.sin_add_mul_I]
  push_cast
  ring

theorem stripSin_re (hz : z ∈ band) : 0 ≤ (stripSin z).re := by
  rw [stripSin_parts, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
  exact mul_nonneg (sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le hz.1)
    (mul_le_of_le_one_right pi_pos.le hz.2)) (cosh_pos _).le

theorem stripSin_imaginary (hz : z.re = 0) :
    stripSin z = (↑(sinh (π*z.im) : ℝ) : ℂ)*Complex.I := by
  rw [stripSin_parts]
  simp [hz]

theorem stripSin_reflect (z : ℂ) : stripSin (reflect z) = star (stripSin z) := by
  rw [stripSin, reflect, mul_sub, mul_one, Complex.sin_sub, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, sin_pi, cos_pi, stripSin, Complex.star_def,
      ← Complex.sin_conj, map_mul, Complex.conj_ofReal]
  simp

@[simp] theorem stripSin_zero : stripSin 0 = 0 := by simp [stripSin]

theorem stripSin_deriv (z : ℂ) :
    HasDerivAt stripSin (Complex.cos ((π:ℂ)*z) * (π:ℂ)) z := by
  have hd : HasDerivAt (fun w => (π:ℂ)*w) (π:ℂ) z := by
    simpa using (hasDerivAt_id' z).const_mul (π:ℂ)
  exact (Complex.hasDerivAt_sin _).comp _ hd

theorem correction_denom (hn : 0 < n) (hz : z ∈ band) : (↑(2*(n:ℝ)):ℂ)+stripSin z ≠ 0 := by
  intro h
  have he := congrArg Complex.re h
  simp at he
  linarith [stripSin_re hz, show (0:ℝ) < n by exact_mod_cast hn]

omit [Nonempty C] in
theorem correction_diff (C : Type*) [Fintype C] (hn : 0 < n) (hz : z ∈ band) :
    DifferentiableAt ℂ (correction C n) z := by
  have h := (stripSin_deriv z).differentiableAt
  exact (h.div (differentiableAt_const _ |>.add h) (correction_denom hn hz)).const_mul _

theorem correction_re (C : Type*) [Fintype C] [Nonempty C]
    (n : ℕ) (hz : z ∈ band) : 0 ≤ (correction C n z).re := by
  rw [correction, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.div_re, Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, zero_add]
  have h := stripSin_re hz
  refine mul_nonneg (div_nonneg (sub_nonneg.mpr Inversion.one_le_q) (by norm_num)) (add_nonneg ?_ ?_)
  · exact div_nonneg (by positivity) (Complex.normSq_nonneg _)
  · exact div_nonneg (mul_self_nonneg _) (Complex.normSq_nonneg _)

theorem correction_reflect (C : Type*) [Fintype C] (n : ℕ) (z : ℂ) :
    correction C n (reflect z) = star (correction C n z) := by
  simp [correction, stripSin_reflect, star_mul, star_div₀, mul_comm]

theorem correction_edge (C : Type*) [Fintype C] (n : ℕ) (hz : z.re = 0) :
    (correction C n z).re =
      (q C - 1)/2*(sinh (π*z.im)^2 / ((2*(n:ℝ))^2 + sinh (π*z.im)^2)) := by
  rw [correction, stripSin_imaginary hz, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.div_re]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_im, Complex.ofReal_re, neg_zero, zero_mul, zero_div, zero_add, add_zero, pow_two]

@[simp] theorem correction_zero (C : Type*) [Fintype C] (n : ℕ) : correction C n 0 = 0 := by
  simp [correction]

theorem correction_deriv (C : Type*) [Fintype C] (hn : 0 < n) :
    HasDerivAt (correction C n) (↑((q C-1)/4 * π / n : ℝ)) 0 := by
  have hd := stripSin_deriv 0
  have h := hd.div ((hd.const_add (↑(2*(n:ℝ)):ℂ))) (correction_denom hn (by simp [band]))
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  convert h.const_mul (↑((q C-1)/2:ℝ) : ℂ) using 1
  · rfl
  simp
  field_simp
  ring

end Quench.Potts
end
