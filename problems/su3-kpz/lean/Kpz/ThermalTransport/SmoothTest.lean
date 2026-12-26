import Kpz.ThermalTransport.Asymmetry
import Kpz.ThermalTransport.FejerJoint
import Kpz.ThermalTransport.ProfileSpectrum
import Kpz.Profile.ScatterOpticalContinuity
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Smooth tests of a measure that need not be symmetric

A smooth function with compact support is a superposition of the kernels `2(1-cos tω)/ω²` and
`2(tω-sin tω)/ω²` with a rapidly decreasing weight (`smooth_kernel`). The integral of the function
against a measure is therefore controlled by the integrals of these two kernels, which are the
variance and the asymmetry of a current spectrum. If the variances of two measures agree up to an
error `ε(1+t²)`, the second measure is symmetric, and the asymmetry of the first one is a linear
function of the time up to an error `ε(1+t²)`, then the integrals of the function differ by at most a
constant times `ε` (`smooth_comparison`). The linear function has no effect because the first moment
of the weight is zero. Continuous functions follow by approximation (`continuous_comparison`).
-/

noncomputable section

open MeasureTheory Real Filter Set FourierTransform
open scoped Topology ContDiff SchwartzMap

namespace Kpz.ThermalTransport
open Kpz.Profile.Optical Kpz.Transport Kpz.ZeroMomentum

lemma fejer_time (t w : ℝ) : fejer (-t) w = fejer t w := by
  rcases eq_or_ne w 0 with rfl | hw
  · rw [fejer_zero,fejer_zero,neg_sq]
  · rw [fejer_of_ne hw,fejer_of_ne hw,mul_neg,cos_neg]

lemma fejer_neg (t w : ℝ) : fejer t (-w) = fejer t w := by
  rcases eq_or_ne w 0 with rfl | hw
  · rw [neg_zero]
  · rw [fejer_of_ne hw,fejer_of_ne (neg_ne_zero.mpr hw),neg_mul,cos_neg,neg_sq]

lemma oddKernel_joint : Continuous fun x : ℝ × ℝ => oddKernel x.1 x.2 := by
  unfold oddKernel
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (x : ℝ × ℝ) s => 2*(x.1-s)*sin (x.2*s)) (by fun_prop) continuous_fst

/-- The complex kernel. -/
def waveKernel (t w : ℝ) : ℂ := (fejer t w : ℂ) - Complex.I*oddKernel t w

lemma waveKernel_mul (t w : ℝ) : ((w^2:ℝ):ℂ)*waveKernel t w =
    -2*(Complex.exp (-(w*t:ℝ)*Complex.I) - 1 + (w*t:ℝ)*Complex.I) := by
  have h₁ : ((w^2:ℝ):ℂ)*(fejer t w:ℂ) = ((2*(1-cos (w*t)):ℝ):ℂ) := by
    rw [← fejer_mul]; push_cast; ring
  have h₂ : ((w^2:ℝ):ℂ)*(oddKernel t w:ℂ) = ((2*(w*t-sin (w*t)):ℝ):ℂ) := by
    rw [← oddKernel_mul]; push_cast; ring
  have h₃ : Complex.exp (-(w*t:ℝ)*Complex.I) = (cos (w*t):ℂ) - sin (w*t)*Complex.I := by
    rw [Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,Complex.ofReal_cos,Complex.ofReal_sin]
    ring
  rw [waveKernel,mul_sub,h₁,show ((w^2:ℝ):ℂ)*(Complex.I*(oddKernel t w:ℂ)) =
    Complex.I*(((w^2:ℝ):ℂ)*(oddKernel t w:ℂ)) by ring,h₂,h₃]
  push_cast; ring

lemma waveKernel_joint : Continuous fun x : ℝ × ℝ => waveKernel x.1 x.2 :=
  (Complex.continuous_ofReal.comp fejer_joint).sub
    (continuous_const.mul (Complex.continuous_ofReal.comp oddKernel_joint))

lemma waveKernel_norm (t w : ℝ) : ‖waveKernel t w‖ ≤ 2*t^2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real]
  linarith [fejer_norm t w,oddKernel_norm t w,Real.norm_eq_abs (oddKernel t w)]

lemma waveKernel_neg (t w : ℝ) :
    waveKernel t w + waveKernel t (-w) = 2*(fejer t w : ℂ) := by
  rw [waveKernel,waveKernel,fejer_neg,oddKernel_neg]; push_cast; ring

lemma waveKernel_integral (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    ∫ w, waveKernel t w ∂μ =
      ((∫ w, fejer t w ∂μ : ℝ) : ℂ) - Complex.I*((∫ w, oddKernel t w ∂μ : ℝ) : ℂ) := by
  have h₄ : Integrable (fun w => (fejer t w : ℂ)) μ :=
    ((integrable_const (t^2)).mono' (fejer_continuous _).aestronglyMeasurable
      (ae_of_all _ fun w => fejer_norm _ w)).ofReal
  have h₅ : Integrable (fun w => Complex.I*(oddKernel t w : ℂ)) μ :=
    (((integrable_const (t^2)).mono' (oddKernel_continuous _).aestronglyMeasurable
      (ae_of_all _ fun w => oddKernel_norm _ w)).ofReal).const_mul _
  rw [← integral_complex_ofReal,← integral_complex_ofReal,← integral_const_mul Complex.I,
    ← integral_sub h₄ h₅]
  rfl

attribute [local irreducible] waveKernel fejer oddKernel

lemma waveKernel_continuous (t : ℝ) : Continuous (waveKernel t) := by
  have h := waveKernel_joint.comp (Continuous.prodMk_right t)
  exact h

lemma waveKernel_time (w : ℝ) : Continuous fun s : ℝ => waveKernel (2*π*s) w := by
  have h := waveKernel_joint.comp (by fun_prop : Continuous fun s : ℝ => (2*π*s,w))
  exact h

/-- The kernels at the times `2πs` as functions of a pair. -/
lemma waveKernel_pair : Continuous fun x : ℝ × ℝ => waveKernel (2*π*x.1) x.2 := by
  have h := waveKernel_joint.comp (by fun_prop : Continuous fun x : ℝ × ℝ => (2*π*x.1,x.2))
  exact h

lemma fejer_pair : Continuous fun x : ℝ × ℝ => fejer (2*π*x.1) x.2 := by
  have h := fejer_joint.comp (by fun_prop : Continuous fun x : ℝ × ℝ => (2*π*x.1,x.2))
  exact h

variable {f : ℝ → ℝ}

/-- The function `w²f(w)` is the Fourier transform of a rapidly decreasing function `g`. Since it
vanishes to the second order at zero, the first two moments of `g` are zero. -/
lemma smooth_transform (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ g : ℝ → ℂ, Continuous g ∧ Integrable (fun s => ‖g s‖*(1+(2*π*s)^2)) ∧
      (∀ w : ℝ, ∫ s, Complex.exp (-(w*(2*π*s):ℝ)*Complex.I)*g s = ((w^2*f w : ℝ) : ℂ)) ∧
      (∫ s, g s = 0) ∧ ∫ s : ℝ, (s:ℂ)*g s = 0 := by
  have h₀ : HasCompactSupport fun w : ℝ => ((w^2*f w : ℝ) : ℂ) :=
    (hc.mul_left (f := fun w => w^2)).comp_left (g := fun x : ℝ => (x:ℂ)) Complex.ofReal_zero
  have h₁ : ContDiff ℝ ∞ fun w : ℝ => ((w^2*f w : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_id.pow 2).mul hf)
  obtain ⟨φ,hφ⟩ : ∃ φ : 𝓢(ℝ,ℂ), φ = h₀.toSchwartzMap h₁ := ⟨_,rfl⟩
  have hφ' (w : ℝ) : φ w = ((w^2*f w : ℝ) : ℂ) := by rw [hφ]; rfl
  obtain ⟨g,hg⟩ : ∃ g : 𝓢(ℝ,ℂ), g = 𝓕⁻ φ := ⟨_,rfl⟩
  have hgφ : 𝓕 (g : ℝ → ℂ) = φ := by
    rw [← SchwartzMap.fourier_coe,hg,fourier_fourierInv_eq]
  have hg₀ : Integrable (g : ℝ → ℂ) := g.integrable
  have hg₁ : Integrable fun s : ℝ => s • g s := by
    have h := g.integrable_pow_mul volume 1
    refine h.mono (continuous_id.smul g.continuous).aestronglyMeasurable
      (ae_of_all _ fun s => le_of_eq ?_)
    rw [norm_smul,pow_one,norm_mul,norm_norm,norm_norm]
  have hg₂ : Integrable fun s : ℝ => ‖g s‖*(1+(2*π*s)^2) := by
    have h := (g.integrable_pow_mul volume 0).add ((g.integrable_pow_mul volume 2).const_mul ((2*π)^2))
    refine h.congr (ae_of_all _ fun s => ?_)
    simp only [Pi.add_apply,pow_zero,one_mul,Real.norm_eq_abs,sq_abs]
    ring
  have he (w : ℝ) : ∫ s, Complex.exp (-(w*(2*π*s):ℝ)*Complex.I)*g s = φ w := by
    rw [← hgφ,Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    simp only [smul_eq_mul]
    congr 2; push_cast; ring
  have hz : ∫ s, g s = 0 := by
    have h := he 0
    simp only [zero_mul,Complex.ofReal_zero,neg_zero,Complex.exp_zero,one_mul,hφ'] at h
    rw [h]; simp
  have hz₁ : ∫ s : ℝ, (s:ℂ)*g s = 0 := by
    have h₂ := Real.hasDerivAt_fourier hg₀ hg₁ 0
    rw [hgφ] at h₂
    have h₃ : HasDerivAt (fun w : ℝ => (φ w : ℂ)) 0 0 := by
      have h₄ : HasDerivAt (fun w : ℝ => w^2*f w) 0 0 := by
        have h₅ := ((hasDerivAt_id (0:ℝ)).pow 2).mul
          ((hf.differentiable (by simp)).differentiableAt.hasDerivAt (x := (0:ℝ)))
        refine h₅.congr_deriv ?_
        simp
      have h₅ := h₄.ofReal_comp
      rw [Complex.ofReal_zero] at h₅
      exact h₅.congr_of_eventuallyEq (Eventually.of_forall hφ')
    have h₄ := h₂.unique h₃
    rw [Real.fourier_real_eq_integral_exp_smul] at h₄
    have h₅ : (∫ s : ℝ, Complex.exp ((-2*π*s*(0:ℝ):ℝ)*Complex.I) •
        ((-2*π*Complex.I*s) • g s)) = -2*π*Complex.I*∫ s : ℝ, (s:ℂ)*g s := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      simp only [smul_eq_mul,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul]
      ring
    have h₆ : -2*π*Complex.I*(∫ s : ℝ, (s:ℂ)*g s) = 0 := h₅.symm.trans h₄
    refine (mul_eq_zero.mp h₆).resolve_left ?_
    simp [pi_ne_zero]
  exact ⟨g,g.continuous,hg₂,fun w => (he w).trans (hφ' w),hz,hz₁⟩

/-- **A smooth function with compact support as a superposition of the kernels.** -/
theorem smooth_kernel (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ ψ : ℝ → ℂ, Continuous ψ ∧ Integrable (fun s => ‖ψ s‖*(1+(2*π*s)^2)) ∧
      (∫ s : ℝ, (s:ℂ)*ψ s = 0) ∧ ∀ w, (f w : ℂ) = ∫ s, ψ s*waveKernel (2*π*s) w := by
  obtain ⟨g,hgc,hg₂,he,hz,hz₁⟩ := smooth_transform hf hc
  have hg₀ : Integrable g := by
    refine hg₂.mono' hgc.aestronglyMeasurable (ae_of_all _ fun s => ?_)
    exact le_mul_of_one_le_right (norm_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))
  have hg₁ : Integrable fun s : ℝ => (s:ℂ)*g s := by
    refine hg₂.mono' (by fun_prop) (ae_of_all _ fun s => ?_)
    rw [norm_mul,Complex.norm_real,mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have h₁ : |s| ≤ |2*π*s| := by
      rw [abs_mul,abs_of_pos two_pi_pos]
      exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [pi_gt_three])
    rw [Real.norm_eq_abs,← sq_abs (2*π*s)]
    nlinarith [sq_nonneg (|2*π*s|-1)]
  have hi (w : ℝ) : Integrable fun s : ℝ => (-(1/2:ℂ)*g s)*waveKernel (2*π*s) w := by
    refine hg₂.mono' ((continuous_const.mul hgc).mul (waveKernel_time w)).aestronglyMeasurable
      (ae_of_all _ fun s => ?_)
    rw [norm_mul,norm_mul]
    have h₂ := waveKernel_norm (2*π*s) w
    have h₃ : ‖-(1/2:ℂ)‖ = 1/2 := by simp
    rw [h₃]
    calc _ ≤ 1/2*‖g s‖*(2*(2*π*s)^2) := by gcongr
      _ = ‖g s‖*(2*π*s)^2 := by ring
      _ ≤ _ := by gcongr; linarith
  refine ⟨fun s => -(1/2:ℂ)*g s,by fun_prop,?_,?_,?_⟩
  · refine (hg₂.const_mul (1/2)).congr (ae_of_all _ fun s => ?_)
    simp only [norm_mul]
    rw [show ‖-(1/2:ℂ)‖ = 1/2 by simp]; ring
  · simp only [mul_left_comm (_:ℂ) (-(1/2:ℂ))]
    rw [integral_const_mul,hz₁,mul_zero]
  -- the identity away from the frequency zero, and then by continuity
  have hne (w : ℝ) (hw : w ≠ 0) : (f w : ℂ) = ∫ s, -(1/2:ℂ)*g s*waveKernel (2*π*s) w := by
    have hw' : ((w^2:ℝ):ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 hw
    refine mul_left_cancel₀ hw' ?_
    rw [← integral_const_mul]
    have h₂ (s : ℝ) : ((w^2:ℝ):ℂ)*(-(1/2:ℂ)*g s*waveKernel (2*π*s) w) =
        Complex.exp (-(w*(2*π*s):ℝ)*Complex.I)*g s - g s + (w*(2*π)*Complex.I)*((s:ℂ)*g s) := by
      rw [show ((w^2:ℝ):ℂ)*(-(1/2:ℂ)*g s*waveKernel (2*π*s) w) =
        -(1/2:ℂ)*g s*(((w^2:ℝ):ℂ)*waveKernel (2*π*s) w) by ring,waveKernel_mul]
      push_cast; ring
    simp only [h₂]
    have hi₁ : Integrable fun s : ℝ => Complex.exp (-(w*(2*π*s):ℝ)*Complex.I)*g s := by
      refine hg₀.norm.mono' (by fun_prop) (ae_of_all _ fun s => ?_)
      rw [norm_mul,← Complex.ofReal_neg,Complex.norm_exp_ofReal_mul_I,one_mul]
    have hi₂ : Integrable fun s : ℝ => (w*(2*π)*Complex.I)*((s:ℂ)*g s) := by
      exact hg₁.const_mul _
    have h₃ := integral_add (hi₁.sub hg₀) hi₂
    have h₄ := integral_sub hi₁ hg₀
    simp only [Pi.sub_apply] at h₃
    rw [h₃,h₄,he,hz,integral_const_mul,hz₁]
    push_cast; ring
  have hcont : Continuous fun w => ∫ s, -(1/2:ℂ)*g s*waveKernel (2*π*s) w := by
    refine continuous_of_dominated (bound := fun s => ‖g s‖*(1+(2*π*s)^2)) (fun w => (hi w).1)
      (fun w => ae_of_all _ fun s => ?_) hg₂ (ae_of_all _ fun s => ?_)
    · rw [norm_mul,norm_mul,show ‖-(1/2:ℂ)‖ = 1/2 by simp]
      have h₂ := waveKernel_norm (2*π*s) w
      calc _ ≤ 1/2*‖g s‖*(2*(2*π*s)^2) := by gcongr
        _ = ‖g s‖*(2*π*s)^2 := by ring
        _ ≤ _ := by gcongr; linarith
    · exact continuous_const.mul (waveKernel_continuous _)
  have h₂ := Continuous.ext_on (dense_compl_singleton (0:ℝ))
    (Complex.continuous_ofReal.comp hf.continuous) hcont fun w hw => hne w hw
  exact fun w => congrFun h₂ w

/-- The even part of a smooth function uses only the first kernel. -/
lemma smooth_even {ψ : ℝ → ℂ} (hψ : Continuous ψ) (hi : Integrable fun s => ‖ψ s‖*(1+(2*π*s)^2))
    (h : ∀ w, (f w : ℂ) = ∫ s, ψ s*waveKernel (2*π*s) w) (w : ℝ) :
    (((f w+f (-w))/2 : ℝ) : ℂ) = ∫ s, ψ s*(fejer (2*π*s) w : ℂ) := by
  have h₁ (w : ℝ) : Integrable fun s : ℝ => ψ s*waveKernel (2*π*s) w := by
    refine (hi.const_mul 2).mono' (hψ.mul (waveKernel_time w)).aestronglyMeasurable
      (ae_of_all _ fun s => ?_)
    rw [norm_mul]
    calc _ ≤ ‖ψ s‖*(2*(2*π*s)^2) := by gcongr; exact waveKernel_norm _ _
      _ ≤ _ := by nlinarith [norm_nonneg (ψ s)]
  push_cast
  rw [h,h,← integral_add (h₁ _) (h₁ _),← integral_div]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  simp only
  rw [← mul_add,waveKernel_neg]; ring

/-- **Smooth tests of two measures.** The first measure is finite, the second one is symmetric. If the
variances agree up to `ε(1+t²)` and the asymmetry of the first measure is linear in the time up to
`ε(1+t²)`, then the integrals of a smooth function with compact support differ by at most a constant
times `ε`. -/
theorem smooth_comparison (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ ν : Measure ℝ) [IsFiniteMeasure μ] [SFinite ν] {B ε a : ℝ},
      TransformBound ν B → 0 ≤ ε →
      (∀ t, |(∫ w, fejer t w ∂μ) - ∫ w, fejer t w ∂ν| ≤ ε*(1+t^2)) →
      (∀ t, |(∫ w, oddKernel t w ∂μ) - a*t| ≤ ε*(1+t^2)) →
      |(∫ w, f w ∂μ) - ∫ w, f w ∂ν| ≤ C*ε := by
  obtain ⟨ψ,hψ,hi,hz,h⟩ := smooth_kernel hf hc
  have hI : 0 ≤ ∫ s, ‖ψ s‖*(1+(2*π*s)^2) := integral_nonneg fun s => by positivity
  refine ⟨2*(∫ s, ‖ψ s‖*(1+(2*π*s)^2))+1,by positivity,fun μ ν _ _ B ε a hν hε h₁ h₂ => ?_⟩
  -- the integral against the finite measure
  obtain ⟨hμ₀,hμ⟩ : Integrable (fun s => ψ s*(((∫ w, fejer (2*π*s) w ∂μ : ℝ) : ℂ) -
        Complex.I*((∫ w, oddKernel (2*π*s) w ∂μ : ℝ) : ℂ))) ∧
      ((∫ w, f w ∂μ : ℝ) : ℂ) = ∫ s, ψ s*(((∫ w, fejer (2*π*s) w ∂μ : ℝ) : ℂ) -
        Complex.I*((∫ w, oddKernel (2*π*s) w ∂μ : ℝ) : ℂ)) := by
    have h₃ : Integrable (Function.uncurry fun (s w : ℝ) => ψ s*waveKernel (2*π*s) w)
        (volume.prod μ) := by
      refine ((hi.const_mul 2).comp_fst μ).mono' ((hψ.comp continuous_fst).mul
        waveKernel_pair).aestronglyMeasurable (ae_of_all _ fun x => ?_)
      change ‖ψ x.1*waveKernel (2*π*x.1) x.2‖ ≤ 2*(‖ψ x.1‖*(1+(2*π*x.1)^2))
      rw [norm_mul]
      calc _ ≤ ‖ψ x.1‖*(2*(2*π*x.1)^2) := by gcongr; exact waveKernel_norm _ _
        _ ≤ _ := by nlinarith [norm_nonneg (ψ x.1)]
    have h₆ (s : ℝ) : ∫ w, ψ s*waveKernel (2*π*s) w ∂μ =
        ψ s*(((∫ w, fejer (2*π*s) w ∂μ : ℝ) : ℂ) -
          Complex.I*((∫ w, oddKernel (2*π*s) w ∂μ : ℝ) : ℂ)) := by
      rw [integral_const_mul,waveKernel_integral]
    refine ⟨h₃.integral_prod_left.congr (ae_of_all _ h₆),?_⟩
    rw [← integral_complex_ofReal]
    simp only [h]
    rw [← integral_integral_swap h₃]
    exact integral_congr_ae (ae_of_all _ h₆)
  -- the integral against the symmetric measure
  have hfν := hν.integral hf.continuous hc
  have hkν (t : ℝ) : Integrable (fejer t) ν :=
    (hν.integrable t).congr (ae_of_all _ fun w => (fejer_kernel t w).symm)
  have hgν (t : ℝ) : ∫ w, fejer t w ∂ν ≤ (ε+μ.real univ)*(1+t^2) := by
    have h₃ := (abs_le.mp (h₁ t)).1
    have h₄ : ∫ w, fejer t w ∂μ ≤ μ.real univ*t^2 := by
      refine (integral_mono ((integrable_const (t^2)).mono' (fejer_continuous _).aestronglyMeasurable
        (ae_of_all _ fun w => fejer_norm _ w)) (integrable_const _) (fejer_le_sq t)).trans ?_
      rw [integral_const,smul_eq_mul]
    nlinarith [measureReal_nonneg (μ := μ) (s := univ)]
  obtain ⟨hν₀,hν'⟩ : Integrable (fun s => ψ s*((∫ w, fejer (2*π*s) w ∂ν : ℝ) : ℂ)) ∧
      ((∫ w, f w ∂ν : ℝ) : ℂ) = ∫ s, ψ s*((∫ w, fejer (2*π*s) w ∂ν : ℝ) : ℂ) := by
    have h₃ : ∫ w, f w ∂ν = ∫ w, (f w+f (-w))/2 ∂ν := by
      have h₄ : ∫ w, f (-w) ∂ν = ∫ w, f w ∂ν := by
        conv_rhs => rw [← hν.symmetric]
        exact (integral_map measurable_neg.aemeasurable hf.continuous.aestronglyMeasurable).symm
      have h₅ : Integrable (fun w => f (-w)) ν := by
        have h₆ := hfν
        rw [← hν.symmetric] at h₆
        exact (integrable_map_measure hf.continuous.aestronglyMeasurable
          measurable_neg.aemeasurable).mp h₆
      rw [integral_div,integral_add hfν h₅,h₄]; ring
    have h₄ : AEStronglyMeasurable (Function.uncurry fun (s w : ℝ) => ψ s*(fejer (2*π*s) w : ℂ))
        (volume.prod ν) := ((hψ.comp continuous_fst).mul
      (Complex.continuous_ofReal.comp fejer_pair)).aestronglyMeasurable
    have h₅ (s : ℝ) : ∫ w, ‖ψ s*(fejer (2*π*s) w : ℂ)‖ ∂ν = ‖ψ s‖*∫ w, fejer (2*π*s) w ∂ν := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      simp only
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (fejer_nonneg _ _)]
    have h₆ : Integrable (Function.uncurry fun (s w : ℝ) => ψ s*(fejer (2*π*s) w : ℂ))
        (volume.prod ν) := by
      refine (integrable_prod_iff h₄).mpr ⟨ae_of_all _ fun s => by
        have h₇ := ((hkν (2*π*s)).ofReal (𝕜 := ℂ)).const_mul (ψ s)
        exact h₇,?_⟩
      refine (hi.const_mul (ε+μ.real univ)).mono' h₄.norm.integral_prod_right'
        (ae_of_all _ fun s => ?_)
      change ‖∫ w, ‖ψ s*(fejer (2*π*s) w : ℂ)‖ ∂ν‖ ≤ _
      rw [h₅,Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
        (integral_nonneg fun w => fejer_nonneg _ _))]
      refine (mul_le_mul_of_nonneg_left (hgν _) (norm_nonneg _)).trans (le_of_eq ?_)
      ring
    have h₇ (s : ℝ) : ∫ w, ψ s*(fejer (2*π*s) w : ℂ) ∂ν =
        ψ s*((∫ w, fejer (2*π*s) w ∂ν : ℝ) : ℂ) := by
      rw [integral_const_mul,integral_complex_ofReal]
    refine ⟨h₆.integral_prod_left.congr (ae_of_all _ h₇),?_⟩
    rw [h₃,← integral_complex_ofReal]
    simp only [smooth_even hψ hi h]
    rw [← integral_integral_swap h₆]
    exact integral_congr_ae (ae_of_all _ h₇)
  -- the linear function of the time
  obtain ⟨hl₀,hl⟩ : Integrable (fun s : ℝ => (Complex.I*a*(2*π))*((s:ℂ)*ψ s)) ∧
      ∫ s : ℝ, (Complex.I*a*(2*π))*((s:ℂ)*ψ s) = 0 := by
    refine ⟨Integrable.const_mul ?_ _,by rw [integral_const_mul,hz,mul_zero]⟩
    refine hi.mono' (by fun_prop) (ae_of_all _ fun s => ?_)
    rw [norm_mul,Complex.norm_real,mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have h₃ : |s| ≤ |2*π*s| := by
      rw [abs_mul,abs_of_pos two_pi_pos]
      exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [pi_gt_three])
    rw [Real.norm_eq_abs,← sq_abs (2*π*s)]
    nlinarith [sq_nonneg (|2*π*s|-1)]
  have h₃ : ‖((∫ w, f w ∂μ : ℝ) : ℂ) - ((∫ w, f w ∂ν : ℝ) : ℂ)‖ ≤
      ∫ s, (2*ε)*(‖ψ s‖*(1+(2*π*s)^2)) := by
    have h₄ := integral_add (hμ₀.sub hν₀) hl₀
    simp only [Pi.sub_apply] at h₄
    rw [hl,add_zero,integral_sub hμ₀ hν₀,← hμ,← hν'] at h₄
    rw [← h₄]
    refine norm_integral_le_of_norm_le (hi.const_mul _) (ae_of_all _ fun s => ?_)
    obtain ⟨x,hx⟩ : ∃ x, x = (∫ w, fejer (2*π*s) w ∂μ) - ∫ w, fejer (2*π*s) w ∂ν := ⟨_,rfl⟩
    obtain ⟨y,hy⟩ : ∃ y, y = (∫ w, oddKernel (2*π*s) w ∂μ) - a*(2*π*s) := ⟨_,rfl⟩
    have h₄ := h₁ (2*π*s)
    have h₅ := h₂ (2*π*s)
    rw [← hx] at h₄
    rw [← hy] at h₅
    have h₆ : ψ s*(((∫ w, fejer (2*π*s) w ∂μ : ℝ) : ℂ) -
        Complex.I*((∫ w, oddKernel (2*π*s) w ∂μ : ℝ) : ℂ)) -
          ψ s*((∫ w, fejer (2*π*s) w ∂ν : ℝ) : ℂ) + (Complex.I*a*(2*π))*((s:ℂ)*ψ s) =
        ψ s*((x:ℂ) - Complex.I*(y:ℂ)) := by
      rw [hx,hy]; push_cast; ring
    rw [h₆,norm_mul]
    have h₇ : ‖(x:ℂ) - Complex.I*(y:ℂ)‖ ≤ 2*(ε*(1+(2*π*s)^2)) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
        Real.norm_eq_abs]
      linarith
    exact (mul_le_mul_of_nonneg_left h₇ (norm_nonneg _)).trans (le_of_eq (by ring))
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,integral_const_mul] at h₃
  refine h₃.trans ?_
  nlinarith

lemma test_integrable {μ : Measure ℝ} {R : ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (hfR : ∀ y, R < |y| → f y = 0) (hμ : μ (Icc (-R) R) < ⊤) : Integrable f μ := by
  obtain ⟨F,hF⟩ := hf.bounded_above_of_compact_support hc
  have h : IntegrableOn f (Icc (-R) R) μ :=
    (integrableOn_const (C := F) hμ.ne).mono' hf.aestronglyMeasurable (ae_of_all _ hF)
  exact h.integrable_of_forall_notMem_eq_zero fun x hx =>
    hfR x (not_le.mp fun h₂ => hx (abs_le.mp h₂))

/-- Changing a test function by at most `b` inside an interval. -/
lemma test_change {g : ℝ → ℝ} {μ : Measure ℝ} {R b M : ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hfR : ∀ y, R < |y| → f y = 0) (hgR : ∀ y, R < |y| → g y = 0) (hb : 0 ≤ b)
    (h : ∀ y, |g y-f y| ≤ b) (hμ : μ (Icc (-R) R) < ⊤) (hM : μ.real (Icc (-R) R) ≤ M) :
    |(∫ y, g y ∂μ) - ∫ y, f y ∂μ| ≤ b*M := by
  have h₁ : Integrable ((Icc (-R) R).indicator fun _ => b) μ :=
    (integrableOn_const hμ.ne).integrable_indicator measurableSet_Icc
  rw [← integral_sub hg hf,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le h₁ (ae_of_all _ fun y => ?_)).trans ?_
  · by_cases hy : y ∈ Icc (-R) R
    · rw [indicator_of_mem hy,Real.norm_eq_abs]; exact h y
    · have h₂ : R < |y| := not_le.mp fun h₂ => hy (abs_le.mp h₂)
      rw [indicator_of_notMem hy,hfR y h₂,hgR y h₂,sub_zero,norm_zero]
  · rw [integral_indicator_const _ measurableSet_Icc,smul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left hM hb

/-- **Continuous tests of two families of measures.** If the variances and the asymmetries become
close as in `smooth_comparison`, with an error that tends to zero, then the integrals of a continuous
function with compact support become close. -/
theorem continuous_comparison {ι : Type*} {l : Filter ι} {μ ν : ι → Measure ℝ}
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, SFinite (ν i)] {B : ℝ} (hB : 0 ≤ B) (a : ι → ℝ)
    (hf : Continuous f) (hc : HasCompactSupport f) (hν : ∀ᶠ i in l, TransformBound (ν i) B)
    (h₁ : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ t,
      |(∫ w, fejer t w ∂μ i) - ∫ w, fejer t w ∂ν i| ≤ ε*(1+t^2))
    (h₂ : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ t, |(∫ w, oddKernel t w ∂μ i) - a i*t| ≤ ε*(1+t^2)) :
    Tendsto (fun i => (∫ w, f w ∂μ i) - ∫ w, f w ∂ν i) l (𝓝 0) := by
  obtain ⟨R,F,hR,_,hs,_⟩ := compact_data hf hc
  have hR₀ : 0 < R := by linarith
  have hR₁ : |R⁻¹| ≤ 1 := by rw [abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ hR
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨M,hM⟩ : ∃ M, M = 2*R^2*(B+2) := ⟨_,rfl⟩
  have hM₀ : 0 < M := by rw [hM]; positivity
  obtain ⟨b,hb⟩ : ∃ b, b = ε/(4*M) := ⟨_,rfl⟩
  have hb₀ : 0 < b := by rw [hb]; positivity
  obtain ⟨g,hg,hgf,hgs⟩ := hf.exists_contDiff_approx ⊤ (ε := fun _ => b) continuous_const
    (fun _ => hb₀)
  have hgc : HasCompactSupport g := hc.mono hgs
  have hfR (y : ℝ) (hy : R < |y|) : f y = 0 := hs y (by linarith)
  have hgR (y : ℝ) (hy : R < |y|) : g y = 0 := by
    by_contra h₃
    exact hgs h₃ (hfR y hy)
  have hgf' (y : ℝ) : |g y-f y| ≤ b := by rw [← Real.dist_eq]; exact (hgf y).le
  obtain ⟨C,hC,hcomp⟩ := smooth_comparison hg hgc
  have he : 0 < ε/(4*C) := by positivity
  filter_upwards [hν,h₁ _ he,h₂ _ he,h₁ 1 one_pos] with i hi hi₁ hi₂ hi₃
  have hk (t : ℝ) (μ : Measure ℝ) : ∫ w, kernT t w ∂μ = ∫ w, fejer t w ∂μ :=
    integral_congr_ae (ae_of_all _ fun w => (fejer_kernel t w).symm)
  have hμi : (∫ x, kernT R⁻¹ x ∂μ i) ≤ B+2 := by
    have h₃ := (abs_le.mp (hi₃ R⁻¹)).2
    have h₄ := hi.bound _ hR₁
    rw [hk] at h₄ ⊢
    have h₅ : (R⁻¹)^2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hR₁
    linarith
  obtain ⟨hm₁,hm₂⟩ := measure_bound hR₀ (finite_kernel _) hμi
  obtain ⟨hn₁,hn₂⟩ := measure_bound hR₀ (hi.integrable _) (hi.bound _ hR₁)
  have hn₃ : (ν i).real (Icc (-R) R) ≤ M := hn₂.trans (by rw [hM]; gcongr; linarith)
  have hb₁ (μ : Measure ℝ) (hμ : μ (Icc (-R) R) < ⊤) : Integrable f μ ∧ Integrable g μ :=
    ⟨test_integrable hf hc hfR hμ,test_integrable hg.continuous hgc hgR hμ⟩
  have h₃ := test_change (hb₁ _ hm₁).1 (hb₁ _ hm₁).2 hfR hgR hb₀.le hgf' hm₁ (hm₂.trans hM.ge)
  have h₄ := test_change (hb₁ _ hn₁).1 (hb₁ _ hn₁).2 hfR hgR hb₀.le hgf' hn₁ hn₃
  have h₅ := hcomp (μ i) (ν i) hi he.le hi₁ hi₂
  have h₆ : b*M = ε/4 := by rw [hb]; field_simp
  have h₇ : C*(ε/(4*C)) = ε/4 := by field_simp
  rw [h₆,abs_le] at h₃ h₄
  rw [h₇,abs_le] at h₅
  rw [Real.dist_eq,sub_zero,abs_lt]
  constructor <;> linarith [h₃.1,h₃.2,h₄.1,h₄.2,h₅.1,h₅.2]

end Kpz.ThermalTransport
