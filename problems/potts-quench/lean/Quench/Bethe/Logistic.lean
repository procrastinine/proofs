module

public import Quench.Rapidities.Smoothing
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Transforming the hyperbolic secant by a beta integral
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Bethe

open MeasureTheory Set Real
open scoped ComplexConjugate


private theorem logistic_factor (t : ℝ) (s : ℂ) :
    ↑(sigmoid t * (1-sigmoid t)) *
       ((sigmoid t:ℂ)^(s-1) * (1-(sigmoid t:ℂ))^(1-s-1)) =
    (↑(1-sigmoid t):ℂ) * Complex.exp (↑t*s) := by
  have hp := sigmoid_pos t
  have hq := sub_pos.mpr (sigmoid_lt_one t)
  have hp' : (sigmoid t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hq' : (↑(1-sigmoid t):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have h : log (sigmoid t) - log (1-sigmoid t) = t := by
    rw [← sigmoid_neg,← sigmoid_mul_rexp_neg, log_mul hp.ne' (exp_pos _).ne', log_exp]
    ring
  rw [Complex.ofReal_mul,show (1:ℂ)-↑(sigmoid t)=↑(1-sigmoid t) by push_cast; rfl,
    show (1:ℂ)-s-1= -s by ring,Complex.cpow_sub s 1 hp',Complex.cpow_one,Complex.cpow_def_of_ne_zero hp',
    Complex.cpow_def_of_ne_zero hq',← Complex.ofReal_log hp.le,← Complex.ofReal_log hq.le]
  have hv : Complex.exp (↑(log (sigmoid t))*s) *
       Complex.exp (↑(log (1-sigmoid t))*(-s)) = Complex.exp (↑t*s) := by
    rw [← Complex.exp_add, mul_neg,← sub_eq_add_neg,← sub_mul,← Complex.ofReal_sub,h]
  rw [← hv]
  field_simp

private def unitMap (x : ℝ) := sigmoid (2*π*x)

private theorem unit_image : unitMap '' (Set.univ: Set ℝ) = Set.Ioo 0 1 := by
  rw [Set.image_univ,← range_sigmoid]
  refine Set.Subset.antisymm (fun _ ⟨x,hx⟩ => ⟨_,hx⟩) ?_
  rintro _ ⟨x,rfl⟩
  exact ⟨x/(2*π),by unfold unitMap; field_simp⟩

private theorem unit_deriv (x : ℝ) :
    HasDerivAt unitMap (2*π*(unitMap x*(1-unitMap x))) x := by
  unfold unitMap
  rw [mul_comm (2*π) (sigmoid _ * _)]
  simpa only [Function.comp_def,mul_one] using
    (hasDerivAt_sigmoid (2*π*x)).comp x ((hasDerivAt_id' x).const_mul (2*π))

theorem sigmoid_beta (s : ℂ) :
    Complex.betaIntegral s (1-s) =
    (↑(2*π:ℝ):ℂ) * ∫ x : ℝ, ↑(1-sigmoid (2*π*x)) * Complex.exp (↑(2*π*x)*s) := by
  have hd (x : ℝ) (_ : x ∈ (Set.univ : Set ℝ)) := (unit_deriv x).hasDerivWithinAt (s := Set.univ)
  have hi : Set.InjOn unitMap Set.univ := fun _ _ _ _ h =>
    mul_left_cancel₀ (show (2:ℝ)*π ≠ 0 by positivity) (sigmoid_injective h)
  rw [Complex.betaIntegral,intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo,← unit_image,
    integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hd hi,
    setIntegral_univ,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  dsimp only [unitMap]
  have he := sigmoid_pos (2*π*x)
  have hp := sub_pos.mpr (sigmoid_lt_one (2*π*x))
  rw [abs_of_pos (by positivity),Complex.real_smul,Complex.ofReal_mul,
    mul_assoc,logistic_factor]

end Quench.Bethe
end
