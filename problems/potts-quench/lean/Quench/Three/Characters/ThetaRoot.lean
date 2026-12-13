module

public import Quench.Three.Characters.ThetaSeries

/-!
# Cancellation of the principal square roots under inversion
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Modular

open Complex hiding eta
open scoped Real
open FourPhase ModularForm

variable {z : ℂ}

theorem root_scale : (60:ℂ) ^ (1/2:ℂ) = 2 * (Real.sqrt 15:ℂ) := by
  have h : Real.sqrt 60 = 2 * Real.sqrt 15 := by
    rw [show (60:ℝ) = 4*15 by norm_num,Real.sqrt_mul (by norm_num)]
    rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [← show ((Real.sqrt 60:ℝ):ℂ) = 2 * (Real.sqrt 15:ℂ) by rw [h];push_cast;rfl,
    Real.sqrt_eq_rpow,ofReal_cpow (by norm_num)]
  push_cast
  rfl

theorem root_of_angle (hz : 0 < z.im) : (-I*z)^(1/2:ℂ) = (sqrt I)⁻¹ * sqrt z := by
  have h : (-I).arg + z.arg ∈ Set.Ioc (-π) π := by
    rw [arg_neg_I]
    have := arg_nonneg_iff.mpr hz.le
    have := arg_le_pi z
    constructor <;> linarith [Real.pi_pos]
  have hv : (-I)^(1/2:ℂ) = (I ^ (1/2:ℂ))⁻¹ := by
    simpa only [inv_I] using inv_cpow I (1/2) (by rw [arg_I];linarith [Real.pi_pos])
  rw [mul_cpow h,hv,one_div]
  rfl

theorem root_ratio (hz : 0 < z.im) :
    2 * (Real.sqrt 15:ℂ) * (-I*(z/60)) ^ (1/2:ℂ) * eta z = eta (-(1/z)) := by
  have h : (60:ℂ).arg + (-I*(z/60)).arg ∈ Set.Ioc (-π) π := by
    rw [show (60:ℂ).arg = 0 by simp,zero_add]
    exact ⟨neg_pi_lt_arg _,arg_le_pi _⟩
  have he : eta (-(1/z)) = (sqrt I)⁻¹ * (sqrt z * eta z) := by
    rw [← neg_div]
    exact eta_comp_eq_csqrt_I_inv hz
  rw [← root_scale,← mul_cpow h,show (60:ℂ)*(-I*(z/60)) = -I*z by ring,root_of_angle hz,
    he,mul_assoc]

theorem pos_inverse (hz : 0 < z.im) : 0 < (-(1/z)).im := by
  have hn : z ≠ 0 := fun h => by simp [h] at hz
  rw [one_div,neg_im,inv_im,← neg_div,neg_neg]
  exact div_pos hz (normSq_pos.mpr hn)

end Quench.Potts.Three.Modular
end
