module

public import Quench.Potts.Analytic.EndWeight
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Sine estimates for the antiperiodic Cauchy kernel
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Interpolation

open Real Set
open scoped ComplexConjugate

variable {a B T : ℝ} {z s : ℂ}

def stripCos (z : ℂ) := Complex.cos ((π:ℂ)*z)

theorem sin_add (z : ℂ) : stripSin (z+1) = -stripSin z := by
  rw [stripSin,mul_add,mul_one,Complex.sin_add_pi,stripSin]

theorem cos_add (z : ℂ) : stripCos (z+1) = -stripCos z := by
  rw [stripCos,mul_add,mul_one,Complex.cos_add_pi,stripCos]

@[simp] theorem cos_zero : stripCos 0 = 1 := by simp [stripCos]

theorem cos_shift (z : ℂ) : stripCos z = stripSin (z+1/2) := by
  rw [stripSin,mul_add,show (π:ℂ)*(1/2) = π/2 by ring,Complex.sin_add_pi_div_two,stripCos]

theorem cos_norm (z : ℂ) : ‖stripCos z‖ ≤ exp (π*|z.im|) := by
  rw [cos_shift]
  simpa using stripSin_norm (z+1/2)

theorem sin_sq (z : ℂ) : ‖stripSin z‖^2 = sin (π*z.re)^2 + sinh (π*z.im)^2 := by
  rw [stripSin,Inversion.sin_norm]
  simp

theorem sin_ne (hr : |z.re| < 1) (hz : z ≠ 0) : stripSin z ≠ 0 := by
  intro h
  obtain ⟨k,hk⟩ := Complex.sin_eq_zero_iff.mp h
  have he : z = (k:ℂ) :=
    mul_left_cancel₀ (by exact_mod_cast pi_pos.ne' : (π:ℂ) ≠ 0) (hk.trans (mul_comm _ _))
  rw [he,Complex.intCast_re] at hr
  have : |k| < (1:ℤ) := by exact_mod_cast hr
  have hv := abs_lt.mp this
  have : k = 0 := by omega
  exact hz (by rw [he,this,Int.cast_zero])

theorem exp_sine (z : ℂ) : exp (π*|z.im|) ≤ 1 + 2 * ‖stripSin z‖ := by
  have he : |sinh (π*z.im)| ≤ ‖stripSin z‖ := by
    rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _),sq_abs,sin_sq]
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [abs_sinh,abs_mul,abs_of_pos pi_pos,sinh_eq] at he
  linarith [exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg pi_pos.le (abs_nonneg z.im)))]

theorem sin_angle {x : ℝ} (hl : 1/16 ≤ x) (hr : x ≤ 1/2) :
    1/8 ≤ sin (π*x) := by
  have he : 2/π * (π*x) = 2*x := by field_simp
  apply le_trans _ (mul_le_sin (mul_nonneg pi_pos.le (by linarith))
    (by nlinarith [pi_pos]))
  rw [he]
  linarith

theorem sin_gap (hl : 1/16 ≤ |z.re|) (hr : |z.re| ≤ 1-1/16) :
    exp (π*|z.im|) ≤ 10 * ‖stripSin z‖ := by
  have hs : 1/8 ≤ sin (π*|z.re|) := by
    rcases le_total |z.re| (1/2) with h|h
    · exact sin_angle hl h
    rw [← sin_pi_sub,show π-π*|z.re| = π*(1-|z.re|) by ring]
    exact sin_angle (by linarith) (by linarith)
  have hu : sin (π*|z.re|)^2 = sin (π*z.re)^2 := by
    rcases le_total 0 z.re with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,mul_neg,sin_neg,neg_sq]
  have ht : 1/8 ≤ ‖stripSin z‖ := by
    rw [← sq_le_sq₀ (by norm_num) (norm_nonneg _),sin_sq,← hu]
    exact (pow_le_pow_left₀ (by norm_num) hs 2).trans (le_add_of_nonneg_right (sq_nonneg _))
  linarith [exp_sine z]

theorem sin_height (h : 1 ≤ |z.im|) :
    exp (π*|z.im|) ≤ 4 * ‖stripSin z‖ := by
  have hu : 1 ≤ π*|z.im| :=
    one_le_mul_of_one_le_of_one_le (by linarith [two_le_pi]) h
  linarith [exp_sine z,add_one_le_exp (π*|z.im|)]

theorem upper (z : ℂ) : ‖stripCos z + stripSin z * Complex.I‖ = exp (-(π*z.im)) := by
  rw [stripCos,stripSin,Complex.cos_add_sin_I,Complex.norm_exp]
  simp

theorem lower (z : ℂ) : ‖stripCos z - stripSin z * Complex.I‖ = exp (π*z.im) := by
  rw [stripCos,stripSin,Complex.cos_sub_sin_I,Complex.norm_exp]
  simp

end Quench.Potts.Interpolation
end
