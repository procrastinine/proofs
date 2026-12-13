module

public import Quench.Three.Contour.DilogLanden

/-!
# The reflection constant from a sixth root of unity

At exp(iπ/3) the Landen transform and the complementary argument
coincide. Comparing the two identities determines the normalization
without a limiting evaluation at the singular point one.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology Complex
namespace Quench.Potts.Contour

def sixthAngle : ℂ := ((Real.pi/3 : ℝ):ℂ) * I

def sixth : ℂ := exp sixthAngle

theorem sixth_re : sixth.re = 1/2 := by
  rw [sixth,sixthAngle,exp_re]
  simp [Real.cos_pi_div_three]

theorem sixth_complement : 1-sixth = sixth⁻¹ := by
  rw [sixth,← exp_neg,sixthAngle,← neg_mul,exp_mul_I,exp_mul_I,cos_neg,sin_neg,
    ← ofReal_cos,Real.cos_pi_div_three]
  push_cast
  ring

theorem sixth_logs : log sixth = sixthAngle ∧ log (1-sixth) = -sixthAngle := by
  have hx : sixthAngle.im = Real.pi/3 := by simp [sixthAngle]
  have h : log sixth = sixthAngle := log_exp (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [sixth_complement,log_inv _ (slitPlane_arg_ne_pi (right_slit
    (by rw [sixth_re];norm_num))),h]
  exact ⟨rfl,rfl⟩

theorem offset_eq : offset = -(Real.pi : ℂ)^2/6 := by
  have hb : sixth ∈ bridge := by simp [bridge,sixth_re]; norm_num
  have hl : sixth ∈ left := hb.2
  have hm : landenMap sixth = 1-sixth := by
    have hh := landen_complement hl
    rw [sixth_complement,inv_inv] at hh
    linear_combination -hh
  have h₁ := landen hl
  have h₂ := reflection hb
  rw [hm,sixth_logs.2] at h₁
  rw [sixth_logs.1,sixth_logs.2] at h₂
  have hx : sixthAngle^2 = -(Real.pi : ℂ)^2/9 := by
    rw [sixthAngle,mul_pow,I_sq,ofReal_div,ofReal_ofNat]
    ring
  linear_combination h₁ - h₂ + 3/2*hx

end Quench.Potts.Contour
end
