import Kpz.Yangian.Labels

/-!
# The rotation angle of an edge at real rapidity

A split-Casimir difference `x` close to the width `s` gives the phase `(u + ix/2)/(u - ix/2)`.
The number `angle s u = s²/(s²+4u²)` is the squared sine of half the rotation angle at `x = s`.
It is equal to one at zero rapidity. The phase is compared with the quadratic polynomial in `x`
that has the same value at `x = 0` and at `x = ±s`.
-/

noncomputable section

namespace Kpz.ThermalRegister.Casimir

open Kpz.Yangian

variable {s u x : ℝ}

def angle (s u : ℝ) : ℝ := s^2/(s^2+4*u^2)

lemma angle_zero (hs : s ≠ 0) : angle s 0 = 1 := by
  unfold angle
  rw [zero_pow two_ne_zero,mul_zero,add_zero,div_self (pow_ne_zero 2 hs)]

lemma angle_neg (s u : ℝ) : angle s (-u) = angle s u := by
  unfold angle
  rw [neg_sq]

lemma angle_nonneg (s u : ℝ) : 0 ≤ angle s u := by unfold angle; positivity

lemma angle_pos (hs : 0 < s) (u : ℝ) : 0 < angle s u := by unfold angle; positivity

lemma angle_le_one (s u : ℝ) : angle s u ≤ 1 :=
  div_le_one_of_le₀ (le_add_of_nonneg_right (by positivity)) (by positivity)

lemma angle_mul (hs : 0 < s) (u : ℝ) : angle s u * (s^2+4*u^2) = s^2 :=
  div_mul_cancel₀ _ (by positivity)

lemma denom_square (x u : ℝ) : ‖(u:ℂ) - Complex.I/2*x‖^2 = u^2 + x^2/4 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp
  ring

lemma denom_positive (hx : x ≠ 0) (u : ℝ) : 0 < ‖(u:ℂ) - Complex.I/2*x‖ :=
  norm_pos_iff.mpr (phase_denom hx u)

lemma phase_sub_one (hx : x ≠ 0) (u : ℝ) :
    phase x u - 1 = Complex.I*x/((u:ℂ) - Complex.I/2*x) := by
  rw [phase,div_sub_one (phase_denom hx u)]
  congr 1
  ring

lemma phase_shift (hx : x ≠ 0) (u : ℝ) : (4*u^2+x^2)*‖phase x u - 1‖^2 = 4*x^2 := by
  have h := denom_square x u
  have h₀ := denom_positive hx u
  rw [phase_sub_one hx,norm_div,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs,div_pow,sq_abs,h]
  have h₁ : 0 < u^2+x^2/4 := h ▸ pow_pos h₀ 2
  field_simp

lemma phase_re (hx : x ≠ 0) (u : ℝ) : (4*u^2+x^2)*(1-(phase x u).re) = 2*x^2 := by
  have hn : ‖phase x u‖ = 1 := by
    have h := congrArg norm (phase_unit hx u)
    rw [norm_mul,norm_star,norm_one] at h
    nlinarith [norm_nonneg (phase x u)]
  have h : ‖phase x u - 1‖^2 = 2*(1-(phase x u).re) := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_eq_norm_sq,hn]
    simp
    ring
  have h₁ := phase_shift hx u
  rw [h] at h₁
  linarith

/-- The defect of the quadratic approximation. -/
def phaseDefect (s u x : ℝ) : ℂ :=
  Complex.I*x*(angle s u*(s^2-x^2):ℝ)/((u:ℂ) - Complex.I/2*x)

lemma phase_quadratic (hs : 0 < s) (hx : x ≠ 0) (u : ℝ) :
    ((s^2:ℝ):ℂ)*(phase x u - 1) + ((2*angle s u:ℝ):ℂ)*((x^2:ℝ):ℂ)
      - ((4*u*angle s u:ℝ):ℂ)*Complex.I*(x:ℂ) = phaseDefect s u x := by
  have hd := phase_denom hx u
  have ha : ((angle s u:ℝ):ℂ)*((s:ℂ)^2+4*(u:ℂ)^2) = (s:ℂ)^2 := by
    exact_mod_cast congrArg (fun t : ℝ => (t:ℂ)) (angle_mul hs u)
  rw [phase_sub_one hx,phaseDefect,eq_div_iff hd,sub_mul,add_mul,mul_assoc _ (_/_),
    div_mul_cancel₀ _ hd]
  push_cast
  have hi := Complex.I_sq
  linear_combination (-Complex.I*(x:ℂ))*ha +
    (2*(u:ℂ)*(angle s u:ℂ)*(x:ℂ)^2)*hi

lemma defect_bound (s u x : ℝ) : ‖phaseDefect s u x‖ ≤ 2*|x^2-s^2| := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [phaseDefect,Complex.ofReal_zero,mul_zero,zero_mul,zero_div,norm_zero]
    positivity
  have h₀ := denom_positive hx u
  have h₁ : |x| ≤ 2*‖(u:ℂ) - Complex.I/2*x‖ := by
    apply (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) two_ne_zero).mp
    rw [mul_pow,denom_square,sq_abs]
    nlinarith [sq_nonneg u]
  rw [phaseDefect,norm_div,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_of_nonneg (angle_nonneg s u),
    abs_sub_comm (s^2),div_le_iff₀ h₀]
  calc |x| *(angle s u*|x^2-s^2|) ≤ (2*‖(u:ℂ) - Complex.I/2*x‖)*(1*|x^2-s^2|) := by
        exact mul_le_mul h₁ (mul_le_mul_of_nonneg_right (angle_le_one s u) (abs_nonneg _))
          (mul_nonneg (angle_nonneg s u) (abs_nonneg _)) (by positivity)
    _ = _ := by ring

/-- Edges of length at least half of the width rotate by at least a fixed fraction of the angle. -/
lemma angle_edge (hs : 0 < s) (u : ℝ) (hx : s ≤ 2*|x|) :
    angle s u*(4*u^2+x^2) ≤ 4*x^2 := by
  have h := angle_mul hs u
  have h₀ := angle_nonneg s u
  have h₁ := angle_le_one s u
  have h₂ : s^2 ≤ 4*x^2 := by
    have := pow_le_pow_left₀ hs.le hx 2
    rwa [mul_pow,sq_abs,show (2:ℝ)^2 = 4 by norm_num] at this
  nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂),mul_nonneg h₀ (sq_nonneg x)]

end Kpz.ThermalRegister.Casimir
