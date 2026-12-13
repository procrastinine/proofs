module

public import Kpz.Profile.WaveMomentumExponent

/-!
# A one-row bound for the attenuation of a Poisson product

The integral over a momentum band is bounded by integrating the
one-row Gram estimate in the label variable. The cut measure on this
band need only be sigma-finite.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory

namespace Kpz.Profile.UniformColour.Certificate.Clock.Data

variable {ι Ω X : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] {ν : Measure Ω} [SFinite ν]
    {f g : X → ℝ} {F : Ω → ι → X → ℂ}

omit [Fintype ι] in
/-- A measurable integral over labels controlled by a bound on the
first moment of each label, including signed integrands. -/
theorem integrate_bound {h : X → Ω → ℝ} (hm : Measurable (Function.uncurry h))
    (hg : Integrable g μ)
    (hc : ∀ᵐ z ∂μ, Integrable (h z) ν ∧ (∫ y, |h z y| ∂ν) ≤ g z) :
    Integrable (fun y => ∫ z, h z y ∂μ) ν ∧
    (∫ y, |∫ z, h z y ∂μ| ∂ν) ≤ ∫ z, g z ∂μ := by
  have hi : Integrable (Function.uncurry h) (μ.prod ν) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨hc.mono (fun _ hz => hz.1), hg.mono'
      hm.norm.aestronglyMeasurable.integral_prod_right' ?_⟩
    filter_upwards [hc] with z hz
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [Function.uncurry,Real.norm_eq_abs]
    exact hz.2
  have hj : Integrable (Function.uncurry fun z y => |h z y|) (μ.prod ν) := hi.abs
  refine ⟨hi.integral_prod_right,
    (integral_mono hi.integral_prod_right.abs hj.integral_prod_right ?_).trans ?_⟩
  · intro y
    simpa only [Function.uncurry,Real.norm_eq_abs] using
      norm_integral_le_integral_norm (μ := μ) (fun z => h z y)
  change (∫ y, ∫ z, |h z y| ∂μ ∂ν) ≤ _
  rw [← integral_integral_swap hj]
  exact integral_mono_ae hj.integral_prod_left hg (hc.mono fun _ hz => hz.2)

omit [Fintype ι] in
private lemma integrate_one_row (hf : Measurable f)
    (hm : ∀ i, Measurable (fun z : Ω × X => F z.1 i z.2))
    (hu : ∀ y i z, ‖F y i z‖ = 1)
    (hg : Integrable (fun z => |f z| * g z) μ)
    (hr : ∀ i, ∀ᵐ z ∂μ, f z ≠ 0 → Integrable (fun y => 1-(F y i z).re) ν ∧
      (∫ y, 1-(F y i z).re ∂ν) ≤ g z) (i : ι) :
    let r := fun y => ∫ z, |f z| * (1-(F y i z).re) ∂μ
    Integrable r ν ∧ (∫ y, r y ∂ν) ≤ ∫ z, |f z| * g z ∂μ := by
  intro r
  let h := fun z y => |f z| * (1-(F y i z).re)
  have hn (z : X) (y : Ω) : 0 ≤ h z y := by
    refine mul_nonneg (abs_nonneg _) (sub_nonneg.mpr ?_)
    exact (Complex.re_le_norm _).trans_eq (hu y i z)
  have hm' : Measurable (Function.uncurry h) :=
    ((continuous_abs.measurable.comp hf).comp measurable_fst).mul
      (measurable_const.sub (Complex.continuous_re.measurable.comp ((hm i).comp measurable_swap)))
  have hv : ∀ᵐ z ∂μ, Integrable (h z) ν ∧ (∫ y, |h z y| ∂ν) ≤ |f z| * g z := by
    filter_upwards [hr i] with z hz
    by_cases hzero : f z = 0
    · simp [h,hzero]
    refine ⟨(hz hzero).1.const_mul |f z|,?_⟩
    simp only [abs_of_nonneg (hn _ _)]
    unfold h
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hz hzero).2 (abs_nonneg _)
  obtain ⟨hi,hb⟩ := integrate_bound hm' hg hv
  exact ⟨hi,(integral_mono hi hi.abs fun _ => le_abs_self _).trans hb⟩

theorem attenuation_bound (hf : Measurable f)
    (hm : ∀ i, Measurable (fun z : Ω × X => F z.1 i z.2))
    (hu : ∀ y i z, ‖F y i z‖ = 1)
    (hg : Integrable (fun z => |f z| * g z) μ)
    (hr : ∀ i, ∀ᵐ z ∂μ, f z ≠ 0 → Integrable (fun y => 1-(F y i z).re) ν ∧
      (∫ y, 1-(F y i z).re ∂ν) ≤ g z) :
    Integrable (fun y => attenuation μ f (F y)) ν ∧
      (∫ y, attenuation μ f (F y) ∂ν) ≤
        (Fintype.card ι : ℝ) * ∫ z, |f z| * g z ∂μ := by
  let r := fun i y => ∫ z, |f z| * (1-(F y i z).re) ∂μ
  have hh := integrate_one_row hf hm hu hg hr
  have hi : ∀ i ∈ Finset.univ, Integrable (r i) ν := fun i _ => (hh i).1
  unfold attenuation
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  apply (Finset.sum_le_sum (fun i _ => (hh i).2)).trans
  simp

end Kpz.Profile.UniformColour.Certificate.Clock.Data
