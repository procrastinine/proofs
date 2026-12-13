import Kpz.Profile.WaveUniformShape
import Kpz.Profile.WaveUniformGap
import Kpz.Profile.WavePainleveEndpoint
import Kpz.Profile.WaveInversion

/-!
# Separation of the two Fourier curves

Use the physical coordinates of the limiting colour density and the
stationary density, including their Jacobians. Fourier inversion turns
equality of the curves at a fitted width into equality of the dilated
densities. Their cubic tails exclude every such equality.
-/

noncomputable section

open Real Set Filter MeasureTheory FourierTransform
open scoped Topology ENNReal

namespace Kpz.Profile.UniformColour

open Painleve

lemma cosine_gamma (f : ℝ → ℝ) (p : ℝ) : cosine f p = π * gamma f p := by
  rw [gamma_eq,mul_div_cancel₀ _ pi_pos.ne']
  rfl

variable {f g F W : ℝ → ℝ}

lemma cosine_continuous (hi : Integrable f) (he : Function.Even f) :
    Continuous (cosine f) := by
  rw [show cosine f = fun p => π * gamma f p from funext (cosine_gamma f)]
  exact continuous_const.mul (gamma_continuous hi he)

lemma cosine_vanish (hi : Integrable f) (he : Function.Even f) :
    Tendsto (cosine f) atTop (𝓝 0) := by
  have hp : 0 < 2*π := by positivity
  have ht : Tendsto (spectrum f) atTop (𝓝 0) :=
    (Real.zero_at_infty_fourier (fun x => (f x:ℂ))).mono_left atTop_le_cocompact
  have hu := Complex.continuous_re.continuousAt.tendsto.comp (ht.comp (tendsto_id.atTop_div_const hp))
  rw [Complex.zero_re] at hu
  refine hu.congr' (.of_forall fun x => ?_)
  simp only [Function.comp_apply,id_eq,gamma_spectrum hi he,Complex.ofReal_re]
  rw [mul_div_cancel₀ _ hp.ne',cosine_gamma]

theorem cosine_injective (hc : Continuous f) (hi : Integrable f) (he : Function.Even f)
    (hc' : Continuous g) (hi' : Integrable g) (he' : Function.Even g)
    (h : ∀ p, cosine f p = cosine g p) : f = g := by
  have hz : gamma (f-g) = fun _ => 0 := by
    funext p
    rw [gamma_eq]
    simp only [Pi.sub_apply,mul_sub]
    rw [integral_sub (cosine_integrable hi p) (cosine_integrable hi' p)]
    change (cosine f p - cosine g p) / π = 0
    rw [h,sub_self,zero_div]
  have hs : Function.Even (f-g) := fun x => by simp only [Pi.sub_apply,he x,he' x]
  have hu : Integrable (gamma (f-g)) := by rw [hz]; exact integrable_zero _ _ _
  funext x
  have hv := gamma_transform (hi.sub hi') hs (hc.sub hc') hu x
  simp only [hz,mul_zero,integral_zero,Pi.sub_apply] at hv
  linarith

lemma density_rescale (g : ℝ → ℝ) (a x : ℝ) :
    density g a x = density g 1 (a⁻¹*x)/a := by
  rw [density,density,div_one,inv_mul_eq_div]
  ring

lemma dilation_cosine (g : ℝ → ℝ) {a : ℝ} (ha : 0 < a) (p : ℝ) :
    cosine (density g a) p = cosine (density g 1) (a*p) := by
  let t := fun x => cos (a*p*x) * density g 1 x
  have ht : (fun x => cos (p*x)*density g a x) = fun x => t (a⁻¹*x) / a := by
    funext x
    rw [density_rescale,mul_div_assoc']
    unfold t
    rw [show a*p*(a⁻¹*x) = p*x by field_simp]
  rw [cosine,ht,integral_div,Measure.integral_comp_mul_left t,smul_eq_mul,inv_inv,abs_of_pos ha,
    mul_div_cancel_left₀ _ ha.ne']
  rfl

lemma shape_rescaled (hg : Shape (density g 1)) {a : ℝ} (ha : 0 < a) :
    Shape (density g a) := by
  have h : density g a = fun x => density g 1 (a⁻¹*x)/a := funext (density_rescale g a)
  refine ⟨?_,?_,?_,?_⟩
  · rw [h]
    exact (hg.continuous.comp (continuous_const.mul continuous_id)).div_const _
  · rw [h]
    exact (hg.integrable.comp_mul_left' (by positivity : a⁻¹ ≠ 0)).div_const a
  · intro x
    rw [h]
    simp only [mul_neg,hg.even _]
  rw [← cosine_zero,dilation_cosine _ ha,mul_zero,cosine_zero,hg.mass]

lemma different_cosine (h : TwoTails F W) (hf : Shape (density F 2))
    (hg : Shape (density W 1)) {a : ℝ} (ha : 0 < a) :
    ∃ k : ℝ, 0 < k ∧ cosine (density F 2) k ≠ cosine (density W 1) (a*k) := by
  by_contra! H
  have hg' := shape_rescaled hg ha
  have he : ∀ p, cosine (density F 2) p = cosine (density W a) p := by
    intro p
    rw [dilation_cosine W ha]
    rcases lt_trichotomy 0 p with hp|hp|hp
    · exact H p hp
    · rw [← hp,mul_zero,cosine_zero,cosine_zero,hf.mass,hg.mass]
    rw [← cosine_even _ p, H (-p) (neg_pos.mpr hp),mul_neg,cosine_even]
  have hc := cosine_injective hf.continuous hf.integrable hf.even
    hg'.continuous hg'.integrable hg'.even he
  have hm : Measurable F := by
    have hh : F = fun x => 4 * density F 2 (2*x) := by
      funext x
      rw [density,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0)]
      ring
    rw [hh]
    exact measurable_const.mul (hf.continuous.measurable.comp
      (measurable_const.mul measurable_id))
  have hm' : Measurable W := by
    have hh : W = fun x => 2 * density W 1 x := by
      funext x
      rw [density,div_one]
      ring
    rw [hh]
    exact measurable_const.mul hg.continuous.measurable
  apply h.no_dilation hm hm' ha
  rw [law_dilation hm' ha,law,law,hc]

theorem finite_fourier_gap (h : TwoTails F W) (hf : Shape (density F 2))
    (hg : Shape (density W 1)) :
    FiniteGap (cosine (density F 2)) (cosine (density W 1)) :=
  finite_gap (cosine_continuous hf.integrable hf.even) ((cosine_zero _).trans hf.mass)
    (cosine_vanish hf.integrable hf.even) (cosine_continuous hg.integrable hg.even)
    ((cosine_zero _).trans hg.mass) (cosine_vanish hg.integrable hg.even)
    (fun _ ha => different_cosine h hf hg ha)

end Kpz.Profile.UniformColour
