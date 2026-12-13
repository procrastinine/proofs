module

public import Squeezing.PairFrequencyOneLimit

@[expose] public section

/-!
# The sign of the one-sided response

The low-exponent coefficient has a positive integrand. For the
centered regime the sine integral can instead be expressed as
a positive multiple of the variance integral at exponent γ − 1.
-/

noncomputable section
namespace Squeezing.PairNoise.Frequency.One
open Filter MeasureTheory Set
open scoped Topology

variable {γ : ℝ}

theorem lowIntegral_pos (hγ : 0 < γ) (hu : γ < 1) : 0 < lowIntegral γ := by
  have hi := integrable (velocity_envelope hγ hu)
  have hp : 0 ≤ᵐ[volume.restrict (Ioi 0)] velocity γ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (velocity_pos γ hx).le
  have hh : 0 < ∫ x in Ioi (0:ℝ), velocity γ x := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae hp hi).mpr
    have he : Ioi (0:ℝ) ⊆ Function.support (velocity γ) ∩ Ioi 0 :=
      fun _ hx => ⟨(velocity_pos γ hx).ne',hx⟩
    exact (isOpen_Ioi.measure_pos volume ⟨1,zero_lt_one⟩).trans_le (measure_mono he)
  rw [low_integral hγ] at hh
  exact pos_of_mul_pos_right hh hγ.le

private theorem sine_integrable (hγ : 1 < γ) (hu : γ < 2) :
    IntegrableOn (fun v : ℝ => v^(γ-3)*Real.sin v) (Ioi 0) := by
  apply integrable (E := majorant 1 (γ-2) (γ-3))
  apply envelope zero_le_one (by linarith) (by linarith) (by linarith)
  · intro x hx
    exact (Real.continuousAt_rpow_const x _ (.inl hx.ne')).mul Real.continuous_sin.continuousAt
  · intro x hx
    rw [abs_mul,abs_of_pos (Real.rpow_pos_of_pos hx _),one_mul,
      show γ-2 = γ-3+1 by ring,Real.rpow_add hx,Real.rpow_one]
    exact mul_le_mul_of_nonneg_left (by simpa [abs_of_pos hx] using
      (Real.abs_sin_le_abs (x:=x))) (by positivity)
  intro x hx
  rw [abs_mul,abs_of_pos (Real.rpow_pos_of_pos hx _),one_mul]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

private theorem cosine_integrable (hγ : 1 < γ) (hu : γ < 2) :
    IntegrableOn (fun v : ℝ => v^(γ-4)*(1-Real.cos v)) (Ioi 0) := by
  apply integrable (E := majorant 2 (γ-2) (γ-4))
  apply envelope (by norm_num) (by linarith) (by linarith) (by linarith)
  · intro x hx
    exact (Real.continuousAt_rpow_const x _ (.inl hx.ne')).mul
      (continuousAt_const.sub Real.continuous_cos.continuousAt)
  · intro x hx
    rw [abs_mul,abs_of_pos (Real.rpow_pos_of_pos hx _),
      abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _)),
      show γ-2 = γ-4+2 by ring,Real.rpow_add hx,Real.rpow_two,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by nlinarith [Real.one_sub_sq_div_two_le_cos (x:=x)])
      (by positivity)
  intro x hx
  rw [abs_mul,abs_of_pos (Real.rpow_pos_of_pos hx _),
    abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _)),mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.neg_one_le_cos x]) (by positivity)

private theorem boundary_eq (γ : ℝ) {x : ℝ} (hx : 0 < x) :
    kernel x*x^(γ-1) = x^(γ-3)*(1-Real.cos x) := by
  rw [kernel_eq hx.ne',show γ-3 = γ-1-2 by ring,Real.rpow_sub hx (γ-1) 2,Real.rpow_two]
  ring

private theorem boundary_deriv (γ : ℝ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun v : ℝ => kernel v*v^(γ-1))
      ((γ-3)*(x^(γ-4)*(1-Real.cos x))+x^(γ-3)*Real.sin x) x := by
  have hh := (Real.hasDerivAt_rpow_const (x:=x) (p:=γ-3) (.inl hx.ne')).mul
    ((Real.hasDerivAt_cos x).const_sub 1)
  rw [show γ-3-1 = γ-4 by ring,neg_neg,mul_assoc] at hh
  apply hh.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hx] with y hy
  exact boundary_eq γ hy

private theorem boundary_limit (hu : γ < 2) :
    Tendsto (fun x : ℝ => kernel x*x^(γ-1)) atTop (𝓝 0) := by
  have ht := (tendsto_rpow_neg_atTop (by linarith : 0 < 3-γ)).mul_const 2
  rw [zero_mul,show -(3-γ) = γ-3 by ring] at ht
  apply squeeze_zero' _ _ ht
  · filter_upwards [eventually_gt_atTop 0] with x hx
    exact mul_nonneg (kernel_nonneg _) (by positivity)
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [boundary_eq γ hx]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.neg_one_le_cos x]) (by positivity)

theorem high_integral_parts (hγ : 1 < γ) (hu : γ < 2) :
    highIntegral γ = (3-γ) * ∫ v in Ioi (0:ℝ), v^(γ-4)*(1-Real.cos v) := by
  have hi := sine_integrable hγ hu
  have hj := cosine_integrable hγ hu
  have hc := kernel_continuous.mul (Real.continuous_rpow_const (sub_nonneg.mpr hγ.le))
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto (hc.continuousWithinAt (x := 0))
    (fun x hx => boundary_deriv γ x hx) ((hj.const_mul (γ-3)).add hi) (boundary_limit hu)
  rw [integral_add (hj.const_mul (γ-3)) hi,integral_const_mul,Pi.mul_apply,Real.zero_rpow (sub_pos.mpr hγ).ne',
    mul_zero,sub_zero] at hh
  unfold highIntegral
  linarith

theorem highIntegral_pos (hγ : 1 < γ) (hu : γ < 2) : 0 < highIntegral γ := by
  have hh := area_pos (sub_pos.mpr hγ) (by linarith)
  rw [area_formula (sub_pos.mpr hγ),show γ-1-3 = γ-4 by ring] at hh
  have ht := pos_of_mul_pos_right hh (sub_pos.mpr hγ).le
  rw [high_integral_parts hγ hu]
  apply mul_pos (by linarith)
  simpa only [mul_comm] using! ht

end Squeezing.PairNoise.Frequency.One
