module

public import Quench.Thermal.Harmonic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The imaginary-time harmonic of a single thermal transition

An antiderivative with equal endpoint values compares the cosine
coefficient with the zeroth moment. This argument keeps degenerate
levels and works for either sign of the energy difference.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Kubo

open Real

def mass (a : ℝ) := ∫ s in (0:ℝ)..1, exp (a*s)

theorem mass_nonneg (a : ℝ) : 0 ≤ mass a :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ => (exp_pos _).le

theorem harmonic_primitive (a b s : ℝ) :
    HasDerivAt (fun x : ℝ => (a*(cos (b*x)-1)+b*sin (b*x))*exp (a*x))
      ((a^2+b^2)*(cos (b*s)*exp (a*s))-a^2*exp (a*s)) s := by
  have h := (hasDerivAt_id' s).const_mul b
  convert (((h.cos.sub_const 1).const_mul a).fun_add (h.sin.const_mul b)).fun_mul
    ((hasDerivAt_id' s).const_mul a).exp using 1
  ring

theorem moment_identity (a : ℝ) (m : ℕ) :
    (a^2+(2*π*m)^2) * (∫ s in (0:ℝ)..1, cos ((2*π*m)*s)*exp (a*s)) =
      a^2 * mass a := by
  let b := 2*π*m
  have hs : sin b = 0 := by
    simpa only [b,sub_zero,sin_zero,neg_zero,mul_comm (m:ℝ)] using sin_nat_mul_two_pi_sub 0 m
  have hc : cos b = 1 := by rw [show b = m*(2*π) by unfold b;ring,cos_nat_mul_two_pi]
  have h₁ : Continuous (fun s : ℝ => (a^2+b^2)*(cos (b*s)*exp (a*s))) := by fun_prop
  have h₂ : Continuous (fun s : ℝ => a^2*exp (a*s)) := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun s _ => harmonic_primitive a b s) ((h₁.sub h₂).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at h
  refine sub_eq_zero.mp ?_
  simpa only [mass,mul_one,mul_zero,hs,hc,cos_zero,sin_zero,sub_self,zero_add,zero_mul] using h

theorem mass_harmonic (a : ℝ) (m : ℕ) :
    (∫ s in (0:ℝ)..1, cos ((2*π*m)*s)*exp (a*s)) =
      mass a * Thermal.kernel m (a/(2*π)) := by
  by_cases hm : m = 0
  · simp [hm,Thermal.kernel,mass]
  rw [Thermal.kernel,ite_eq_right hm]
  have h : (a/(2*π))^2 / ((a/(2*π))^2+(m:ℝ)^2) =
      a^2/(a^2+(2*π*m)^2) := by field_simp
  rw [h,← mul_div_assoc,eq_div_iff (by positivity),mul_comm,mul_comm (mass a)]
  exact moment_identity a m

end Quench.Potts.Kubo
end
