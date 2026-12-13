module

public import Mathlib.Analysis.Fourier.LpSpace

/-!
# Fourier transforms of square-integrable steps

At finite time the step is in both L¹ and L². Testing against smooth
compactly supported functions identifies the two transforms almost
everywhere, in the Fourier convention with frequency measured in
cycles. The same identification will apply to truncations of the
limiting transform.
-/

@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory FourierTransform SchwartzMap
open scoped Topology ENNReal ContDiff

namespace Kpz.Profile.Step

abbrev Signal := Lp ℂ 2 (volume : Measure ℝ)

lemma norm_square (u : Signal) : ‖u‖^2 = ∫ x, ‖u x‖^2 := by
  apply Complex.ofReal_injective
  have he : inner ℂ u u = (‖u‖ : ℂ)^2 := inner_self_eq_norm_sq_to_K u
  rw [← integral_complex_ofReal,Complex.ofReal_pow,← he,L2.inner_def]
  exact integral_congr_ae (.of_forall fun x => by
    dsimp only
    rw [Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K _)

lemma norm_square_of_ae {u : Signal} {f : ℝ → ℂ} (hu : ⇑u =ᵐ[volume] f) :
    ‖u‖^2 = ∫ x, ‖f x‖^2 := by
  rw [norm_square]
  exact integral_congr_ae (hu.mono fun _ h => by simp only [h])

lemma square_integrable (u : Signal) : Integrable fun x => ‖u x‖^2 :=
  (memLp_two_iff_integrable_sq_norm (Lp.memLp u).aestronglyMeasurable).mp (Lp.memLp u)

private theorem represent {u : Signal} {f : ℝ → ℂ} (hf : Continuous f)
    (he : ∀ g : 𝓢(ℝ,ℂ), Lp.toTemperedDistribution u g = ∫ x, g x • f x) :
    ⇑u =ᵐ[volume] f := by
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp u).locallyIntegrable (by norm_num)) hf.locallyIntegrable
  intro g hg hc
  have h₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hc.comp_left rfl
  have h₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  simpa using he (h₁.toSchwartzMap h₂)

lemma continuous_transform {f : ℝ → ℂ} (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hf

lemma transform {f : ℝ → ℂ} (hf : Integrable f) (h₂ : MemLp f 2) :
    ⇑(𝓕 (h₂.toLp f) : Signal) =ᵐ[volume] 𝓕 f := by
  refine represent (continuous_transform hf) fun g => ?_
  rw [← Lp.fourier_toTemperedDistribution_eq,TemperedDistribution.fourier_apply,
    Lp.toTemperedDistribution_apply]
  have he : (∫ x, 𝓕 g x • f x) = ∫ x, g x • 𝓕 f x := by
    simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner (g.integrable (μ := volume)) hf
  rw [← he]
  exact integral_congr_ae (h₂.coeFn_toLp.mono fun x hx => by simp only [hx])

lemma inverse_transform {f : ℝ → ℂ} (hf : Integrable f) (h₂ : MemLp f 2) :
    ⇑(𝓕⁻ (h₂.toLp f) : Signal) =ᵐ[volume] 𝓕⁻ f := by
  have hc : Continuous (𝓕⁻ f) := by
    simp_rw [show 𝓕⁻ f = (fun x => 𝓕 f (-x)) from funext (Real.fourierInv_eq_fourier_neg f)]
    exact (continuous_transform hf).comp continuous_neg
  refine represent hc fun g => ?_
  rw [← Lp.fourierInv_toTemperedDistribution_eq,TemperedDistribution.fourierInv_apply,
    Lp.toTemperedDistribution_apply]
  have he : (∫ x, 𝓕⁻ g x • f x) = ∫ x, g x • 𝓕⁻ f x := by
    have hflip : (-innerₗ ℝ).flip = -innerₗ ℝ := by
      change -(innerₗ ℝ).flip = _
      rw [flip_innerₗ]
    simpa only [hflip,SchwartzMap.fourierInv_coe] using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := -innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner.neg (g.integrable (μ := volume)) hf
  rw [← he]
  exact integral_congr_ae (h₂.coeFn_toLp.mono fun x hx => by simp only [hx])

end Kpz.Profile.Step
