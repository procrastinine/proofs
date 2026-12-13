module

public import Mbl.Counting.QuasimodeKernel
public import Mbl.Limits.Frequency
public import Mbl.Transport.Current

/-!
# The frequency kernel of a finite time average

A scalar phase is a one-dimensional unitary group. Its triangular
correlation is the squared norm of its average. Integrating that
identity against a finite spectral measure gives the same formula for
any unitary group, including an unnormalized initial vector.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.ScaleDecay

open MeasureTheory Mbl.Limits
open Mbl.LateTime (phase norm_phase mean continuous_phase)
open scoped InnerProductSpace

private def rotation (z t : ℝ) : ℂ ≃ₗᵢ[ℂ] ℂ where
  toFun x := phase z t * x
  invFun x := (phase z t)⁻¹ * x
  left_inv x := inv_mul_cancel_left₀ (Complex.exp_ne_zero _) x
  right_inv x := mul_inv_cancel_left₀ (Complex.exp_ne_zero _) x
  map_add' x y := mul_add _ _ _
  map_smul' c x := mul_left_comm _ _ _
  norm_map' x := by
    change ‖phase z t * x‖ = ‖x‖
    rw [norm_mul, norm_phase, one_mul]

private def oscillation (z : ℝ) : Dynamics ℂ where
  U := rotation z
  zero x := by
    change phase z 0 * x = x
    simp [phase]
  add s t x := by
    change phase z (s+t) * x = phase z s * (phase z t * x)
    rw [← mul_assoc]
    simp [phase, add_mul, Complex.exp_add]
  continuous x := (continuous_phase z).mul continuous_const

/-- The scalar identity holds at zero frequency as well. -/
theorem kernel_cosine (z T : ℝ) :
    triangular (fun t => Real.cos (t*z)) T = energyKernel T z := by
  have he : (oscillation z).autocorrelation 1 = (fun t => Real.cos (t*z)) := by
    funext t
    change (⟪(1:ℂ), phase z t * 1⟫_ℂ).re = _
    rw [RCLike.inner_apply, mul_one, map_one, mul_one, phase, Complex.exp_ofReal_mul_I_re]
  have hm : (oscillation z).mean 0 T 1 = mean (phase z) T := by
    change (T-0)⁻¹ • (∫ t in (0:ℝ)..T, phase z t * 1) = _
    simp only [mean, sub_zero, mul_one]
  rw [← he, Block.triangular_mean, hm, energyKernel]

variable {T : ℝ}

private theorem integrable_product (μ : Measure ℝ) [IsFiniteMeasure μ] (hT : 0 < T) :
    Integrable (Function.uncurry (fun t z => 2*(T-t)/T^2 * Real.cos (t*z)))
      ((volume.restrict (Set.Ioc 0 T)).prod μ) := by
  have hw : Continuous (fun t : ℝ => 2*(T-t)/T^2) := by fun_prop
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp
    (hw.intervalIntegrable (μ := volume) 0 T)
  refine (Integrable.comp_fst hi μ).mono (by unfold Function.uncurry; fun_prop)
    (Filter.Eventually.of_forall fun ⟨t,z⟩ => ?_)
  simp only [Function.uncurry, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _)
    ((Real.norm_eq_abs _).trans_le (Real.abs_cos_le_one _))

theorem integrable_kernel (μ : Measure ℝ) [IsFiniteMeasure μ] (hT : 0 < T) :
    Integrable (energyKernel T) μ := by
  have he : energyKernel T = fun z => triangular (fun t => Real.cos (t*z)) T :=
    funext fun z => (kernel_cosine z T).symm
  rw [he]
  simp only [triangular,intervalIntegral.integral_of_le hT.le]
  exact (integrable_product μ hT).integral_prod_right

/-- A finite spectral measure suffices. In particular its mass need
not equal one when estimating the motion of a time-averaged vector. -/
theorem kernel_integral (μ : Measure ℝ) [IsFiniteMeasure μ] (hT : 0 < T) :
    triangular (fun t => (charFun μ t).re) T = ∫ z, energyKernel T z ∂μ := by
  have h (t : ℝ) : (charFun μ t).re = ∫ z, Real.cos (t*z) ∂μ := by
    simp only [Mbl.Transport.charFun_real μ, phase, Complex.exp_ofReal_mul_I_re]
  simp_rw [h, ← kernel_cosine, triangular, intervalIntegral.integral_of_le hT.le,
    ← integral_const_mul]
  exact integral_integral_swap (integrable_product μ hT)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {D : Dynamics E} {x : E}

theorem mean_finite_law {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h : ∀ t, (⟪x,D.U t x⟫_ℂ).re = (charFun μ t).re) (hT : 0 < T) :
    ‖D.mean 0 T x‖^2 = ∫ z, energyKernel T z ∂μ := by
  rw [← Block.triangular_mean, ← kernel_integral μ hT]
  exact congrArg (fun f => triangular f T) (funext h)

theorem mean_law {μ : ProbabilityMeasure ℝ} (h : D.HasLaw x μ) (hT : 0 < T) :
    ‖D.mean 0 T x‖^2 = ∫ z, energyKernel T z ∂(μ : Measure ℝ) :=
  mean_finite_law (fun t => congrArg Complex.re (h t)) hT

end Mbl.Counting.ScaleDecay
