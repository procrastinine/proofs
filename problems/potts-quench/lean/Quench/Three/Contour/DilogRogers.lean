module

public import Quench.Three.Contour.DilogDouble

/-!
# Exact identities for the Rogers dilogarithm

With the sign of li used by the logarithmic pairing, the real Rogers
combination is −li(x) plus one half of the product of the two logs.
The identities below retain complex arguments in their common domains.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology Complex
namespace Quench.Potts.Contour

def rogers (z : ℂ) := -li z + log z * log (1-z)/2

variable {z : ℂ}

theorem rogers_reflection (h : z ∈ bridge) :
    rogers z + rogers (1-z) = (Real.pi:ℂ)^2/6 := by
  have he := reflection h
  rw [offset_eq] at he
  rw [rogers,rogers,sub_sub_cancel]
  linear_combination -he

theorem rogers_landen (h : 0 < z.re) :
    rogers (z/(1+z)) = li (-z) - log z * log (1+z)/2 := by
  have h₁ : -z ∈ left := by simp [left];linarith
  have h₂ : 0 < (1+z).re := by simp;linarith
  have hm : landenMap (-z) = z/(1+z) := by simp [landenMap]
  have h₃ : 0 < ((1+z)⁻¹).re := by
    rw [inv_re]
    exact div_pos h₂ (normSq_pos.mpr (slitPlane_ne_zero (right_slit h₂)))
  have hh := landen h₁
  have he := landen_complement h₁
  rw [hm,sub_neg_eq_add] at hh he
  have hl : log (z/(1+z)) = log z - log (1+z) := by
    rw [div_eq_mul_inv,log_positive_mul h h₃,log_inv _ (slitPlane_arg_ne_pi (right_slit h₂)),
      sub_eq_add_neg]
  rw [rogers,he,hl,log_inv _ (slitPlane_arg_ne_pi (right_slit h₂))]
  linear_combination -hh

theorem rogers_double (h : ‖z‖ < 1) (hp : 0 < z.re) :
    2*rogers z = rogers (z^2) + 2*rogers (z/(1+z)) := by
  have h₁ : log (z^2) = 2*log z := by rw [sq,log_positive_mul hp hp,two_mul]
  rw [rogers_landen hp,rogers,rogers,h₁,log_square h,sub_neg_eq_add]
  linear_combination -2 * double h

theorem rogers_half : 2*rogers (1/2) = (Real.pi:ℂ)^2/6 := by
  have h := rogers_reflection (z := 1/2) (by norm_num [bridge])
  rw [show (1:ℂ)-1/2=1/2 by ring,← two_mul] at h
  exact h

theorem rogers_neutral :
    2*rogers (2/3) + rogers (3/4) = (Real.pi:ℂ)^2/3 := by
  have h₁ := rogers_double (z := 1/2) (by norm_num) (by norm_num)
  rw [show ((1:ℂ)/2)^2 = 1/4 by norm_num,show (1:ℂ)/2/(1+1/2)=1/3 by norm_num] at h₁
  have h₂ := rogers_reflection (z := 1/3) (by norm_num [bridge])
  have h₃ := rogers_reflection (z := 1/4) (by norm_num [bridge])
  rw [show (1:ℂ)-1/3=2/3 by norm_num] at h₂
  rw [show (1:ℂ)-1/4=3/4 by norm_num] at h₃
  linear_combination h₁ + 2*h₂ + h₃ - rogers_half

end Quench.Potts.Contour
end
