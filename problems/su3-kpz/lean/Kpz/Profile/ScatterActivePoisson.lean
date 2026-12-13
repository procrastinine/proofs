import Kpz.Profile.ScatterSubgraphCoupling
import Kpz.Profile.LimitPoisson

/-!
# Thinning a Poisson list

A measurable selection multiplies the intensity by its indicator.
Projecting retained points from the subgraph of a density therefore
gives the Poisson generating functional for that density. A vanishing
intensity is allowed and gives the empty list.
-/

noncomputable section
open Set MeasureTheory
open scoped NNReal ENNReal

namespace Kpz.Profile.Scatter

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def retainedFactor (A : Set X) (f : X → ℂ) (x : X) : ℂ :=
  A.indicator (fun y => f y-1) x + 1

omit [MeasurableSpace X] in
lemma retainedFactor_eq {A : Set X} (f : X → ℂ) {x : X} (hx : x ∈ A) :
    retainedFactor A f x = f x := by rw [retainedFactor,indicator_of_mem hx,sub_add_cancel]

omit [MeasurableSpace X] in
lemma retainedFactor_omit {A : Set X} (f : X → ℂ) {x : X} (hx : x ∉ A) :
    retainedFactor A f x = 1 := by rw [retainedFactor,indicator_of_notMem hx,zero_add]

theorem retained_generating [Nonempty X] (ρ : FiniteMeasure X) {A : Set X}
    (ha : MeasurableSet A) {f : X → ℂ} (hf : Measurable f) (hu : ∀ x, ‖f x‖ = 1) :
    (∫ s, sampleProduct (retainedFactor A f) s ∂sampleLaw ρ.mass ρ.normalize) =
      Complex.exp (∫ x in A, f x-1 ∂(ρ : Measure X)) := by
  have hm : Measurable (retainedFactor A f) :=
    ((hf.sub measurable_const).indicator ha).add measurable_const
  have h (x : X) : ‖retainedFactor A f x‖ = 1 := by
    by_cases hx : x ∈ A
    · rw [retainedFactor_eq f hx,hu]
    rw [retainedFactor_omit f hx,norm_one]
  have hi : Integrable f (ρ.normalize : Measure X) :=
    (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable (.of_forall fun x => (hu x).le)
  have he : (∫ u, retainedFactor A f u ∂(ρ.normalize : Measure X)) - 1 =
      ∫ u in A, f u-1 ∂(ρ.normalize : Measure X) := by
    have hsub : Integrable (fun u => f u-1) (ρ.normalize : Measure X) := hi.sub (integrable_const _)
    unfold retainedFactor
    rw [integral_add (hsub.indicator ha) (integrable_const _),
      integral_const,probReal_univ,one_smul,add_sub_cancel_right,integral_indicator ha]
  rw [poisson_product _ _ hm h,he,mass_normalize ρ,Measure.restrict_smul,
    integral_smul_nnreal_measure]
  rfl

namespace Density

variable {μ : Measure Y} [SigmaFinite μ] {e f : Y → ℝ}

/-- The intensity of retained points after forgetting the extra
uniform coordinate. -/
lemma selected_measure (h : Density μ e) (hf : Density μ f) (hle : ∀ y, f y ≤ e y) :
    ((h.law : Measure (Y × ℝ)).restrict (under f)).map Prod.fst =
      μ.withDensity (fun y => ENNReal.ofReal (f y)) := by
  rw [h.restrict hf hle]
  ext S hs
  rw [Measure.map_apply measurable_fst hs,withDensity_apply _ hs,
    ←ofReal_integral_eq_lintegral_ofReal (hf.integrable.integrableOn (s := S))
      (.of_forall hf.nonneg),
    ←hf.count_preimage hs,Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem selected_generating [Nonempty Y] (h : Density μ e) (hf : Density μ f)
    (hle : ∀ y, f y ≤ e y) {F : Y → ℂ} (hm : Measurable F) (hu : ∀ y, ‖F y‖ = 1) :
    (∫ s, sampleProduct (retainedFactor (under f) (F ∘ Prod.fst)) s
      ∂sampleLaw h.law.mass h.law.normalize) =
      Complex.exp (∫ y, (f y : ℂ)*(F y-1) ∂μ) := by
  have hm' : Measurable (fun y => F y-1) := hm.sub measurable_const
  rw [retained_generating _ (under_measurable hf.measurable)
    (hm.comp measurable_fst) (fun p => hu p.1)]
  simp only [Function.comp_apply]
  rw [←integral_map (measurable_fst (β := ℝ)).aemeasurable hm'.aestronglyMeasurable,
    h.selected_measure hf hle,
    integral_withDensity_eq_integral_toReal_smul hf.measurable.ennreal_ofReal (by simp)]
  simp only [ENNReal.toReal_ofReal (hf.nonneg _),Complex.real_smul]

end Density
end Kpz.Profile.Scatter
