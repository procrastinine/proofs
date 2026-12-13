module

public import Quench.Three.Characters.Phases

/-!
# Trigonometric coefficients for the three-state modular action

After reordering, the inversion matrix is a tensor product of two
two-dimensional matrices. Its two independent entries are in the
golden ratio.
-/

@[expose] public section
noncomputable section

open Complex
namespace Quench.Potts.Three.Modular

open Real (pi sqrt goldenRatio)

def gold : ℂ := goldenRatio
def sinFive : ℂ := Real.sin (pi/5)
def scale : ℂ := 2*sinFive / (sqrt 15:ℂ)
def rootFive : ℂ := phase 12
def rootThree : ℂ := phase 20

theorem gold_sq : gold^2 = gold+1 := by
  rw [gold,← ofReal_pow,Real.goldenRatio_sq,ofReal_add,ofReal_one]

theorem gold_ne : gold ≠ 0 := ofReal_ne_zero.mpr Real.goldenRatio_ne_zero

theorem gold_cos : (Real.cos (pi/5):ℂ) = gold/2 := by
  rw [Real.cos_pi_div_five,gold,Real.goldenRatio]
  push_cast
  ring

theorem sinFive_sq : 4*sinFive^2 = 3-gold := by
  have he : sinFive^2 + (Real.cos (pi/5):ℂ)^2 = 1 := by
    rw [sinFive,← ofReal_pow,← ofReal_pow,← ofReal_add,Real.sin_sq_add_cos_sq,ofReal_one]
  rw [gold_cos] at he
  linear_combination 4*he - gold_sq

theorem scale_sq : scale^2 * (3*(1+gold^2)) = 1 := by
  have hs : (sqrt 15:ℂ)^2 = 15 := by
    rw [← ofReal_pow,Real.sq_sqrt (by norm_num)]
    push_cast
    rfl
  rw [scale,div_pow,hs,mul_pow,show (2:ℂ)^2 = 4 by norm_num,sinFive_sq,gold_sq]
  linear_combination -gold_sq/5

theorem scale_ne : scale ≠ 0 := by
  intro h
  have he := scale_sq
  simp [h] at he

theorem scale_gold : scale * gold = 2 * (Real.sin (2*pi/5) : ℂ)/(sqrt 15:ℂ) := by
  rw [show 2*pi/5 = 2*(pi/5) by ring,Real.sin_two_mul]
  simp only [ofReal_mul,ofReal_ofNat]
  rw [gold_cos,scale,sinFive]
  ring

theorem rootFive_eq : rootFive = -gold/2 + sinFive * I := by
  rw [rootFive,phase,show (↑(12:ℤ):ℂ)/30 * (2*pi*I) = (↑(pi-pi/5:ℝ):ℂ)*I by
    push_cast;ring,exp_ofReal_mul_I,Real.cos_pi_sub,Real.sin_pi_sub,ofReal_neg,gold_cos,sinFive]
  ring

theorem rootThree_eq : rootThree = -(1/2) - (sqrt 3:ℂ)/2*I := by
  rw [rootThree,phase,show (↑(20:ℤ):ℂ)/30 * (2*pi*I) = (↑(pi/3+pi:ℝ):ℂ)*I by
    push_cast;ring,exp_ofReal_mul_I,Real.cos_add_pi,Real.sin_add_pi,
    Real.cos_pi_div_three,Real.sin_pi_div_three]
  push_cast
  ring

theorem rootThree_sq : rootThree^2 + rootThree + 1 = 0 := by
  have hc : rootThree^3 = 1 := by
    rw [rootThree,phase_pow,← phase_zero,phase_eq]
    exact ⟨2,by decide⟩
  have hn : rootThree ≠ 1 := by
    rw [rootThree,← phase_zero,Ne,phase_eq]
    rintro ⟨k,h⟩
    omega
  apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
  linear_combination hc

theorem rootFive_sq : rootFive^2 + gold*rootFive + 1 = 0 := by
  rw [rootFive_eq]
  linear_combination sinFive^2 * I_sq - sinFive_sq/4 - gold_sq/4

theorem phase_cube : phase (-1)^3 = -rootFive := by
  rw [rootFive,phase_pow,← neg_one_mul (phase 12),← phase_half,← phase_add,phase_eq]
  exact ⟨-1,by decide⟩

theorem scale_phase :
    scale * phase (-1)^3 * (1+2*rootThree) * (1+gold^2*rootFive) = 1 := by
  have h₁ : -rootFive*(1+gold^2*rootFive) = gold*(gold+2*rootFive) := by
    linear_combination -gold^2 * rootFive_sq + rootFive*(gold+1)*gold_sq
  have h₂ : 1+2*rootThree = -(sqrt 3 : ℂ)*I := by rw [rootThree_eq];ring
  have h₃ : gold + 2*rootFive = 2*sinFive*I := by rw [rootFive_eq];ring
  have h₄ : 4*gold*sinFive^2 = (sqrt 5:ℂ) := by
    have hg : 2*gold-1 = (sqrt 5:ℂ) := by rw [gold,Real.goldenRatio];push_cast;ring
    linear_combination gold*sinFive_sq - gold_sq + hg
  have h₅ : (sqrt 3:ℂ)*(sqrt 5:ℂ) = (sqrt 15:ℂ) := by
    rw [← ofReal_mul,← Real.sqrt_mul (by norm_num),show (3:ℝ)*5 = 15 by norm_num]
  rw [phase_cube,mul_right_comm _ (1+2*rootThree),mul_assoc scale,h₁,h₂,h₃,scale]
  have h₆ : (sqrt 15:ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  field_simp
  linear_combination -4*gold*sinFive^2*(sqrt 3:ℂ)*I_sq + (sqrt 3:ℂ)*h₄ + h₅

end Quench.Potts.Three.Modular
end
