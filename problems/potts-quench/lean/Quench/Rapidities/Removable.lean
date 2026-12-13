module

public import Quench.Rapidities.System
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Analytic.Order

/-!
# Analytic removal of the isotropic singularity
-/

@[expose] public section
noncomputable section

open Finset Filter Set Topology Real MeasureTheory
namespace Quench.Bethe

variable {n : ℕ} {c x y a b m : ℝ} {u : Fin n → ℝ} {z ξ K R : ℝ → ℝ}

variable {γ : ℝ}

theorem arctan_analytic (x : ℝ) : AnalyticAt ℝ arctan x := by
  have hp := (cos_arctan_pos x).ne'
  have ht : AnalyticAt ℝ tan (arctan x) := by
    rw [show tan = sin/cos from funext tan_eq_sin_div_cos]
    exact analyticAt_sin.div analyticAt_cos hp
  have hd : deriv tan (arctan x) ≠ 0 := by rw [deriv_tan];exact one_div_ne_zero (pow_ne_zero _ hp)
  have hi : AnalyticAt ℝ (arctan ∘ tan) (arctan x) := by
    refine analyticAt_id.congr ?_
    filter_upwards [isOpen_Ioo.mem_nhds (arctan_mem_Ioo x)] with y hy
    exact (arctan_tan hy.1 hy.2).symm
  have h := (analyticAt_comp_iff_of_deriv_ne_zero ht hd).mp hi
  rwa [tan_arctan] at h

def scaledSin (γ x : ℝ) := x * dslope sin 0 (γ*x)

def scaledSinh (γ x : ℝ) := x * dslope sinh 0 (γ*x)

@[simp] theorem scaledSin_zero (x : ℝ) : scaledSin 0 x = x := by
  simp [scaledSin,dslope_same,Real.deriv_sin]

@[simp] theorem scaledSinh_zero (x : ℝ) : scaledSinh 0 x = x := by
  simp [scaledSinh,dslope_same,Real.deriv_sinh]

theorem scaledSin_mul (γ x : ℝ) : γ * scaledSin γ x = sin (γ*x) := by
  rw [scaledSin,← mul_assoc]
  by_cases h : γ*x = 0
  · simp [h]
  rw [dslope_of_ne _ h,slope_def_field,sin_zero,sub_zero,sub_zero,mul_div_cancel₀ _ h]

theorem scaledSinh_mul (γ x : ℝ) : γ * scaledSinh γ x = sinh (γ*x) := by
  rw [scaledSinh,← mul_assoc]
  by_cases h : γ*x = 0
  · simp [h]
  rw [dslope_of_ne _ h,slope_def_field,sinh_zero,sub_zero,sub_zero,mul_div_cancel₀ _ h]

theorem scaledSin_pos (hg : 0 ≤ γ) (ha : 0 < a) (hb : 2*γ*a ≤ π) : 0 < scaledSin γ a := by
  rcases hg.eq_or_lt with h|h
  · rwa [← h,scaledSin_zero]
  exact pos_of_mul_pos_right (by rw [scaledSin_mul];exact angle_sine h ha hb) hg

theorem phaseAngle_eq (γ a x : ℝ) :
    phaseAngle γ a x =
      arctan (scaledSinh γ x * cos (γ*a) / (cosh (γ*x) * scaledSin γ a)) / π := by
  by_cases h : γ = 0
  · simp [h]
  rw [phaseAngle,ite_eq_right h,tanh_eq_sinh_div_cosh,← scaledSinh_mul,← scaledSin_mul]
  rw [div_mul_eq_mul_div,div_div,mul_assoc γ,
    mul_left_comm (cosh _) γ,mul_div_mul_left _ _ h]

theorem phaseDensity_eq (γ a x : ℝ) :
    phaseDensity γ a x =
      scaledSin γ (2*a) / (2*π*(scaledSinh γ x^2 + scaledSin γ a^2)) := by
  by_cases h : γ = 0
  · simp only [h,phaseDensity_zero,rational,scaledSin_zero,scaledSinh_zero]
    rw [add_comm (x^2),mul_assoc (2:ℝ) π,mul_div_mul_left _ _ two_ne_zero]
  have he : cosh (2*γ*x) - cos (2*γ*a) =
      2*γ^2*(scaledSinh γ x^2 + scaledSin γ a^2) := by
    rw [mul_assoc,mul_assoc,cosh_two_mul,cos_two_mul']
    have hu := cosh_sq_sub_sinh_sq (γ*x)
    have hv := sin_sq_add_cos_sq (γ*a)
    rw [← scaledSinh_mul] at hu ⊢
    rw [← scaledSin_mul] at hv ⊢
    linarith
  rw [phaseDensity,ite_eq_right h,he,show 2*γ*a = γ*(2*a) by ring,← scaledSin_mul]
  rw [← mul_assoc,← sq,show π * (2*γ^2*(scaledSinh γ x^2 + scaledSin γ a^2)) =
    γ^2*(2*π*(scaledSinh γ x^2 + scaledSin γ a^2)) by ring,
    mul_div_mul_left _ _ (pow_ne_zero _ h)]

end Quench.Bethe
end
