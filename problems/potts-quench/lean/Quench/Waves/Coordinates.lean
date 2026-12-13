module

public import Quench.Waves.Turns

/-!
# Real identities for the two tangent coordinates, including the rational endpoint
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology Real
namespace Quench.Bethe

open Four
open scoped Classical

variable {n : ℕ}
variable {γ c x y : ℝ} {u : Fin n → ℝ}

namespace Momentum

def tangent (γ a x : ℝ) :=
  scaledSinh γ x * cos (γ*a) / (cosh (γ*x) * scaledSin γ a)

theorem tangent_angle (γ a x : ℝ) :
    phaseAngle γ a x = arctan (tangent γ a x) / π := phaseAngle_eq γ a x

private theorem doubled (γ : ℝ) : scaledSin γ 1 =
    2 * scaledSin γ (1/2) * cos (γ*(1/2)) := by
  by_cases h : γ=0
  · simp [h]
  apply mul_left_cancel₀ h
  rw [scaledSin_mul,show γ*1 = 2*(γ*(1/2)) by ring,sin_two_mul,← scaledSin_mul]
  ring

private theorem diff (γ x y : ℝ) :
    scaledSinh γ (y-x) =
    scaledSinh γ y * cosh (γ*x) - cosh (γ*y) * scaledSinh γ x := by
  by_cases h : γ=0
  · simp [h]
  apply mul_left_cancel₀ h
  rw [scaledSinh_mul,mul_sub,sinh_sub,← scaledSinh_mul,← scaledSinh_mul]
  ring

private theorem sine (γ : ℝ) :
    γ^2 * scaledSin γ (1/2)^2 + cos (γ*(1/2))^2 = 1 := by
  rw [← mul_pow,scaledSin_mul,sin_sq_add_cos_sq]

private theorem hyper (γ x : ℝ) :
    cosh (γ*x)^2 - γ^2 * scaledSinh γ x^2 = 1 := by
  rw [← mul_pow,scaledSinh_mul,cosh_sq_sub_sinh_sq]

private theorem add_cos (γ : ℝ) : 1 + cos γ = 2*cos (γ*(1/2))^2 := by
  linarith [show cos γ = 2*cos (γ*(1/2))^2-1 by
    rw [← cos_two_mul,show 2*(γ*(1/2)) = γ by ring]]

private theorem sub_cos (γ : ℝ) : 1 - cos γ = 2*γ^2*scaledSin γ (1/2)^2 := by
  linarith [sine γ,add_cos γ]

variable (hg : 0 ≤ γ) (he : γ ≤ π/2)
include hg he

private theorem reduce (x y : ℝ) :
    1 + cos γ - (1 - cos γ) * tangent γ (1/2) x * tangent γ (1/2) y =
      2 * cos (γ*(1/2))^2 * cosh (γ*(y-x)) / (cosh (γ*x) * cosh (γ*y)) := by
  rw [add_cos,sub_cos,tangent,tangent,mul_sub γ y x,cosh_sub,← scaledSinh_mul,← scaledSinh_mul]
  have hh := scaledSin_pos hg (show 0 < (1/2:ℝ) by norm_num) (by linarith [pi_pos])
  have hx := cosh_pos (γ*x)
  have hy := cosh_pos (γ*y)
  field_simp

theorem contact (x y : ℝ) :
    tangent γ 1 (y-x) *
      (1 + cos γ - (1 - cos γ) * tangent γ (1/2) x * tangent γ (1/2) y) =
    cos γ * (tangent γ (1/2) y - tangent γ (1/2) x) := by
  rw [reduce hg he,tangent,tangent,tangent,diff,mul_one]
  have hh := scaledSin_pos hg (show 0 < (1/2:ℝ) by norm_num) (by linarith [pi_pos])
  have h₁ := scaledSin_pos hg (show 0 < (1:ℝ) by norm_num) (by linarith)
  have hx := cosh_pos (γ*x)
  have hy := cosh_pos (γ*y)
  have hz := cosh_pos (γ*(y-x))
  field_simp
  rw [doubled,show γ*(1/2) = γ/2 by ring]
  ring

theorem energy (x : ℝ) :
    2 * (1 + cos γ - (1 - cos γ) * tangent γ (1/2) x * tangent γ (1/2) x) /
      (1 + tangent γ (1/2) x ^ 2) = 2*π*scaledSin γ 1 * phaseDensity γ (1/2) x := by
  have hh := scaledSin_pos hg (show 0 < (1/2:ℝ) by norm_num) (by linarith [pi_pos])
  have hx := cosh_pos (γ*x)
  have ha : 1 + tangent γ (1/2) x ^ 2 = (scaledSinh γ x ^ 2 + scaledSin γ (1/2) ^ 2) /
      (cosh (γ*x) * scaledSin γ (1/2))^2 := by
    rw [tangent]
    field_simp
    have hs := sine γ
    rw [show γ*(1/2) = γ/2 by ring] at hs
    linear_combination scaledSin γ (1/2)^2 * hyper γ x + scaledSinh γ x ^ 2 * hs
  have hd : 0 < scaledSinh γ x ^ 2 + scaledSin γ (1/2) ^ 2 := by positivity
  rw [reduce hg he,ha,phaseDensity_eq,show (2:ℝ)*(1/2)=1 by norm_num,doubled,sub_self,
    mul_zero,cosh_zero]
  field_simp

end Momentum

end Quench.Bethe
end
