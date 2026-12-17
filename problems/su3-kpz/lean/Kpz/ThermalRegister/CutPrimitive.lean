import Kpz.ThermalRegister.CutWeightedMean

/-!
# The finite primitive of the averaged source

Integrating the derivative of (1 − a) times the imaginary-time
evolution identifies the difference between the averaged and original
matrix as a commutator. The identity also applies at zero inverse
temperature.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace Auxiliary

open MeasureTheory
open scoped Interval

variable (H : Matrix α α ℂ) (β : ℝ) (X : Matrix α α ℂ)

lemma imaginary_ad (t : ℝ) : imaginary H t (adM H X) = adM H (imaginary H t X) := by
  have he := imaginary_spinDeriv H X t
  rw [spinDeriv,imaginary_smul,spinDeriv] at he
  exact smul_right_injective _ Complex.I_ne_zero he

lemma weightedMean_ad {w : ℝ → ℂ} (hw : UnitWeight w) :
    adM H (weightedMean w H β X) = weightedMean w H β (adM H X) := by
  rw [hw.map,weightedMean]
  exact intervalIntegral.integral_congr fun _ _ => congrArg (_ • ·) (imaginary_ad _ _ _).symm

lemma derivative_weighted (a : ℝ) : HasDerivAt
    (fun u : ℝ => firstWeight u • imaginary H (-(u*β)) X)
    (-imaginary H (-(a*β)) X + (-(β:ℂ)) •
       (firstWeight a • imaginary H (-(a*β)) (adM H X))) a := by
  have h₁ : HasDerivAt firstWeight (-1:ℂ) a := by
    refine ((Complex.ofRealCLM.hasDerivAt (x:=a)).const_sub (1:ℂ)).congr_deriv ?_
    exact congrArg Neg.neg Complex.ofReal_one
  have h₂ : HasDerivAt (fun u : ℝ => imaginary H (-(u*β)) X)
      ((-(β:ℂ)) • imaginary H (-(a*β)) (adM H X)) a := by
    refine ((hasDerivAt_imaginary H X (-(a*β))).scomp a ((hasDerivAt_id' a).mul_const β).neg).congr_deriv ?_
    rw [one_mul,ad_apply,← Complex.coe_smul,Complex.ofReal_neg]
  refine (h₁.smul h₂).congr_deriv ?_
  rw [neg_one_smul,smul_comm (firstWeight a),add_comm]

lemma weighted_primitive :
    (-(β:ℂ)) • adM H (weightedMean firstWeight H β X) =
      weightedMean (fun _ => 1) H β X - X := by
  let f (a : ℝ) := -imaginary H (-(a*β)) X
  let g (a : ℝ) := (-(β:ℂ)) • (firstWeight a • imaginary H (-(a*β)) (adM H X))
  have h₁ : IntervalIntegrable f volume 0 1 := (imag_continuous H β X).neg.intervalIntegrable ..
  have h₂ : IntervalIntegrable g volume 0 1 :=
    (UnitWeight.first.integrable H β (adM H X)).smul (-(β:ℂ))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := 1) (fun v _ => derivative_weighted H β X v) (h₁.add h₂)
  rw [intervalIntegral.integral_add h₁ h₂] at he
  simp only [f,g,intervalIntegral.integral_neg,intervalIntegral.integral_smul,firstWeight,
    Complex.ofReal_one,Complex.ofReal_zero,sub_self,zero_smul,sub_zero,one_smul,zero_mul,
    neg_zero,imaginary_zero,zero_sub] at he
  rw [weightedMean_ad _ _ _ UnitWeight.first,weightedMean_one,imagAverage_apply]
  rw [neg_add_eq_sub,sub_eq_iff_eq_add,add_comm] at he
  rw [sub_eq_add_neg]
  exact he

end Auxiliary
end Kpz.ThermalTransport
