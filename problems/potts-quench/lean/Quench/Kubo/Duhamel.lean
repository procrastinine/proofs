module

public import Quench.Matrices.HeatProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Linear response of a noncommuting Gibbs factor

For any complete real normed algebra, interpolate between the biased
and unbiased generators in imaginary time. The fundamental theorem
of calculus gives an exact difference formula whose limit is the
Duhamel derivative.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Kubo

open NormedSpace

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem split_deriv (X Y : A) (s : ℝ) :
    HasDerivAt (fun u : ℝ => exp (u • Y) * exp ((1-u) • X))
      (exp (s • Y) * (Y-X) * exp ((1-s) • X)) s := by
  have h := (hasDerivAt_exp_smul_const' X (1-s)).scomp s ((hasDerivAt_id' s).const_sub 1)
  have he := (hasDerivAt_exp_smul_const Y s).mul h
  simp only [Function.comp_apply] at he
  rw [neg_smul,one_smul,mul_neg,← sub_eq_add_neg,← mul_assoc,← sub_mul,← mul_sub] at he
  exact he

theorem exp_diff (X Y : A) :
    exp Y - exp X = ∫ s in (0:ℝ)..1, exp (s • Y) * (Y-X) * exp ((1-s) • X) := by
  let +nondep : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  have hc : Continuous fun s : ℝ => exp (s • Y) * (Y-X) * exp ((1-s) • X) :=
    ((exp_continuous.comp (continuous_id.smul continuous_const)).mul continuous_const).mul
      (exp_continuous.comp ((continuous_const.sub continuous_id).smul continuous_const))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => split_deriv X Y s)
    (hc.intervalIntegrable _ _)]
  simp

theorem exp_deriv (X B : A) :
    HasDerivAt (fun h : ℝ => exp (X + h • B))
      (∫ s in (0:ℝ)..1, exp (s • X) * B * exp ((1-s) • X)) 0 := by
  let +nondep : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  let F (h s : ℝ) := exp (s • (X + h • B)) * B * exp ((1-s) • X)
  have hc : Continuous (Function.uncurry F) := by
    unfold F Function.uncurry
    refine Continuous.mul (Continuous.mul (exp_continuous.comp ?_) continuous_const)
      (exp_continuous.comp ?_) <;> fun_prop
  have ht := (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := MeasureTheory.volume) hc 0 1).continuousAt (x := (0:ℝ))
  have ht' := ht.tendsto
  simp only [F,zero_smul,add_zero] at ht'
  refine hasDerivAt_iff_tendsto_slope.mpr ((ht'.mono_left nhdsWithin_le_nhds).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hn : h ≠ 0 := hh
  simp only [slope_fun_def,sub_zero,vsub_eq_sub,zero_smul,add_zero,
    exp_diff X (X+h • B),add_sub_cancel_left,mul_smul_comm,smul_mul_assoc,
    intervalIntegral.integral_smul, inv_smul_smul₀ hn]

/-- For a centred detector the derivative of the denominator cancels.
The same formula applies to any continuous linear detector and
normalization, and to biases of either sign. -/
theorem normalized_deriv (X B : A) (d Z : A →L[ℝ] ℝ) (b : ℝ)
    (hd : d (exp X) = 0) (hZ : Z (exp X) ≠ 0) :
    HasDerivAt (fun h : ℝ => d (exp (X + h • (b • B))) / Z (exp (X + h • (b • B))))
      (b * ∫ s in (0:ℝ)..1, d (exp (s • X) * B * exp ((1-s) • X)) / Z (exp X)) 0 := by
  let +nondep : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  have hc : Continuous fun s : ℝ => exp (s • X) * B * exp ((1-s) • X) :=
    ((exp_continuous.comp (continuous_id.smul continuous_const)).mul continuous_const).mul
      (exp_continuous.comp ((continuous_const.sub continuous_id).smul continuous_const))
  have he := exp_deriv X (b • B)
  have h₁ := d.hasFDerivAt.comp_hasDerivAt 0 he
  have h₂ := Z.hasFDerivAt.comp_hasDerivAt 0 he
  have h := h₁.fun_div h₂ (by simpa using hZ)
  simp only [Function.comp_def,zero_smul,add_zero,hd,zero_mul,sub_zero,
    mul_smul_comm,smul_mul_assoc,intervalIntegral.integral_smul,map_smul,smul_eq_mul] at h
  rw [intervalIntegral.integral_div,d.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)]
  convert h using 1
  field_simp

end Quench.Potts.Kubo
end
