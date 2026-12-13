module

public import Kpz.Profile.WaveMomentumLists

/-!
# The real and imaginary parts of a signed Poisson exponent

The sign attached to a point selects a phase or its conjugate. The
real part is consequently weighted by the absolute intensity, whereas
the imaginary part depends linearly on the signed weights. This
calculation works for any integrable pair of weights.
-/

@[expose] public section

noncomputable section

open Real MeasureTheory
open scoped ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Clock.Data

variable {ι X : Type*} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} {F : ι → X → ℂ}

/-- A positive label contributes its phase and a negative one the
complex conjugate. -/
def oriented (F : ι → X → ℂ) (z : (ι × Bool) × X) :=
  if z.1.2 then F z.1.1 z.2 else conj (F z.1.1 z.2)

def attenuation (μ : Measure X) (f : X → ℝ) (F : ι → X → ℂ) : ℝ :=
  ∑ i, ∫ z, |f z| * (1 - (F i z).re) ∂μ

def meanPhase (μ : Measure X) (f : X → ℝ) (F : ι → X → ℂ) : ℝ :=
  ∑ i, ∫ z, f z * (F i z).im ∂μ

private lemma oriented_exp (u : ℝ) (z : ℂ) :
    ((|u|:ℝ):ℂ) * ((if decide (0 ≤ u) then z else conj z)-1) =
    -((|u| *(1-z.re):ℝ):ℂ) + ((u*z.im:ℝ):ℂ)*Complex.I := by
  by_cases h : 0 ≤ u
  · apply Complex.ext <;> simp [h,abs_of_nonneg h]
    ring
  · apply Complex.ext <;> simp [h,abs_of_neg (lt_of_not_ge h)]
    ring

omit [Fintype ι] in
lemma attenuation_integrable (hi : Integrable f μ)
    (hm : ∀ i, Measurable (F i)) (hu : ∀ i z, ‖F i z‖ = 1) (i : ι) :
    Integrable (fun z => |f z| *(1-(F i z).re)) μ := by
  refine (hi.abs.mul_const 2).mono'
    (hi.abs.aestronglyMeasurable.mul
      (measurable_const.sub (Complex.continuous_re.measurable.comp (hm i))).aestronglyMeasurable) (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have h := Complex.abs_re_le_norm (F i z)
  rw [hu] at h
  exact (abs_sub _ _).trans (by rw [abs_one]; linarith)

omit [Fintype ι] in
lemma phase_integrable (hi : Integrable f μ)
    (hm : ∀ i, Measurable (F i)) (hu : ∀ i z, ‖F i z‖ = 1) (i : ι) :
    Integrable (fun z => f z * (F i z).im) μ := by
  refine hi.abs.mono'
    (hi.aestronglyMeasurable.mul (Complex.continuous_im.measurable.comp (hm i)).aestronglyMeasurable)
    (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) ((Complex.abs_im_le_norm _).trans_eq (hu i z))

lemma meanPhase_linear (hf : Integrable f μ) (hg : Integrable g μ)
    (hm : ∀ i, Measurable (F i)) (hu : ∀ i z, ‖F i z‖ = 1) (x t : ℝ) :
    meanPhase μ (fun z => -x*f z + t*g z) F = t*meanPhase μ g F - x*meanPhase μ f F := by
  simp only [meanPhase,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [show ∀ z, (-x*f z+t*g z)*(F i z).im =
    t*(g z*(F i z).im)-x*(f z*(F i z).im) from fun z => by ring]
  rw [integral_sub ((phase_integrable hg hm hu i).const_mul t)
    ((phase_integrable hf hm hu i).const_mul x),integral_const_mul,integral_const_mul]

theorem signed_exponent (hf : Integrable f μ) (hg : Integrable g μ)
    (hm : ∀ i, Measurable (F i)) (hu : ∀ i z, ‖F i z‖ = 1) (x t : ℝ) :
    let b := fun z => -x*f z + t*g z
    (∏ i, Complex.exp (∫ z, ((|b z|:ℝ):ℂ) *
      (oriented F ((i,decide (0 ≤ b z)),z)-1) ∂μ)) =
      Complex.exp (-(attenuation μ b F:ℂ) +
        (((t*meanPhase μ g F:ℝ):ℂ) - ((x*meanPhase μ f F:ℝ):ℂ))*Complex.I) := by
  intro b
  have hb : Integrable b μ := (hf.const_mul (-x)).add (hg.const_mul t)
  rw [← Complex.ofReal_sub, ← meanPhase_linear hf hg hm hu]
  change _ = Complex.exp (-(attenuation μ b F:ℂ) + (meanPhase μ b F:ℂ)*Complex.I)
  rw [← Complex.exp_sum]
  congr 1
  simp only [meanPhase,attenuation,Complex.ofReal_sum,← Finset.sum_neg_distrib,
    Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [oriented,oriented_exp]
  have hl : Integrable (fun z => -((|b z| *(1-(F i z).re):ℝ):ℂ)) μ :=
    (attenuation_integrable hb hm hu i).ofReal.neg
  have hr : Integrable (fun z => ((b z*(F i z).im:ℝ):ℂ)*Complex.I) μ :=
    (phase_integrable hb hm hu i).ofReal.mul_const _
  rw [integral_add hl hr,
    integral_neg,integral_mul_const,integral_complex_ofReal,integral_complex_ofReal]

end Kpz.Profile.UniformColour.Certificate.Clock.Data
