import Kpz.Profile.ScatterSubgraphCoupling

/-!
# Integrable observations under a sampled density

The estimate of a row displacement may grow quadratically in
rapidity. Integrability is required only after multiplication by
the rate of active rows.
-/
noncomputable section
open Set MeasureTheory Kpz.Profile.Scatter
open scoped NNReal ENNReal

namespace Kpz.ModeExclusion.Quantum

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [SigmaFinite μ]
    {f e F : Y → ℝ}

lemma under_integral (hf : Density μ f) (hm : Measurable F) (hp : ∀ y, 0 ≤ F y)
    (hi : Integrable (fun y => f y * F y) μ) :
    let A := (under f).indicator (fun p => F p.1)
    Integrable A (μ.prod volume) ∧
      (∫ x, A x ∂μ.prod volume) = ∫ y, f y * F y ∂μ := by
  intro A
  have hm' : Measurable A := (hm.comp measurable_fst).indicator (under_measurable hf.measurable)
  have ha (p : Y × ℝ) : 0 ≤ A p := Set.indicator_nonneg (fun _ _ => hp _) _
  have hs (y) : (fun z => A (y,z)) = (Ioo 0 (f y)).indicator (fun _ => F y) := by
    funext z
    simp [A,Set.indicator,under_iff,mem_Ioo]
  have he (y) : ∫ z, A (y,z) = f y * F y := by
    rw [hs,integral_indicator_const _ measurableSet_Ioo,Real.volume_real_Ioo,
      sub_zero,max_eq_left (hf.nonneg y),smul_eq_mul]
  have h : Integrable A (μ.prod volume) := by
    refine (integrable_prod_iff hm'.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · refine .of_forall fun y => ?_
      rw [hs,integrable_indicator_iff measurableSet_Ioo]
      exact integrableOn_const (by rw [Real.volume_Ioo];exact ENNReal.ofReal_ne_top)
    simp_rw [Real.norm_of_nonneg (ha _),he]
    exact hi
  refine ⟨h,?_⟩
  rw [integral_prod _ h]
  exact integral_congr_ae (.of_forall he)

theorem active_integral [Nonempty Y] (h : Density μ e) (hf : Density μ f)
    (hle : ∀ y, f y ≤ e y) (hρ : 0 < (h.law.mass:ℝ)) (hm : Measurable F)
    (hp : ∀ y, 0 ≤ F y) (hi : Integrable (fun y => f y * F y) μ) :
    let A := (under f).indicator (fun p => F p.1)
    Integrable A (h.law.normalize : Measure (Y × ℝ)) ∧
      (h.law.mass:ℝ)*(∫ p, A p ∂(h.law.normalize : Measure (Y × ℝ))) =
        ∫ y, f y * F y ∂μ := by
  intro A
  obtain ⟨hI,hE⟩ := under_integral hf hm hp hi
  have h₁ : Integrable A (h.law : Measure (Y × ℝ)) :=
    hI.mono_measure Measure.restrict_le_self
  refine ⟨?_,?_⟩
  · rw [mass_normalize h.law] at h₁
    have hpos : 0 < h.law.mass := hρ
    exact (integrable_smul_measure (ENNReal.coe_ne_zero.mpr hpos.ne') ENNReal.coe_ne_top).mp h₁
  rw [mass_normalize_integral,←hE]
  change (∫ p in under e, A p ∂μ.prod volume) = ∫ p, A p ∂μ.prod volume
  rw [←integral_indicator (under_measurable h.measurable)]
  exact integral_congr_ae (.of_forall (fun p => by
    simp only [A,Set.indicator_indicator,inter_eq_self_of_subset_right (under_mono hle)]))

end Kpz.ModeExclusion.Quantum
