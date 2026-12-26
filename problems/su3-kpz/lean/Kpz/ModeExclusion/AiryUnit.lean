import Kpz.ModeExclusion.HeightMoment

/-!
# From a stationary height transition to the scalar test

We use one independently resampled initial interval for the
far-field bound. On compact intervals the requisite joint density
comes from conditional absolute continuity of the later increments.
Both arguments refer to the same unit-time covariance kernel.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal RealInnerProductSpace

namespace Kpz.ModeExclusion

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : Ω → ℝ → ℝ} {H : ℝ → Ω → ℝ → ℝ} {r : ℝ}

open Growth SpatialBrownian

namespace Height

variable {K : Ω → ℝ → ℝ → ℝ}

private lemma lift_control {F : Ω → ℝ → ℝ} {C D : ℝ}
    (h : UnitControl μ F C) (hc : C ≤ D) :
    UnitControl (μ.prod μ) (fun ω s => F ω.1 s) D := by
  intro j a ha
  obtain ⟨M,hm,hi,he,hp⟩ := h j a ha
  refine ⟨M ∘ Prod.fst,hm.comp measurable_fst,
    (measurePreserving_fst.integrable_comp hi.aestronglyMeasurable).mpr hi,?_,
    Measure.quasiMeasurePreserving_fst.ae hp⟩
  simpa [Function.comp_def,integral_fun_fst] using he.trans hc

omit [MeasurableSpace Ω] in
private lemma inside (H : ℝ → Ω → ℝ → ℝ) (hr : 0 ≤ r) (u i : Ω) (y : ℝ)
    (hy : y ∈ Set.Icc 0 r) :
    resampled H r (u,i) y - resampled H r (u,i) 0 = initialPath H i y - initialPath H i 0 := by
  simp only [resampled,splice_inside _ _ hy,splice_inside _ _ (Set.left_mem_Icc.mpr hr),
    sub_self,sub_zero]

private def build (hk : AiryTransition μ H K) (h : Scaling μ H)
    (hac : LocalAC μ H) (x : ℝ) (hr : 0 ≤ r) {D : ℝ}
    (hd : momentCost ≤ D) (hu : UnitControl μ
      (fun ω s => K ω (nearest x r+s) (nearest x r) + s^2) D) :
    UnitSheet μ μ (unitKernel μ H) 2 x r D where
  initial := resampled H r
  landscape := K
  height := evolved H K r
  noise := initialPath H
  input := h.initial.grid
  output := hk.grid h hac hr
  observes := hk.observes h hac hr x
  inside := inside H hr
  outside := fun u i j => splice_outside hr (initialPath H u) (initialPath H i) (initialPath H j)
  formula := hk.resampled_formula h hr x
  brownian := (hk.input h hac hr).control (nearest x r) hd
  airy := lift_control (μ := μ) (C := D) (D := D)
    (F := fun ω s => K ω (nearest x r+s) (nearest x r) + s^2) hu le_rfl

theorem AiryTransition.unit_law (hk : AiryTransition μ H K) (h : Scaling μ H)
    (hac : LocalAC μ H) : UnitLaw (unitKernel μ H) := by
  obtain ⟨C,hc,hu⟩ := hk.moments
  refine ⟨h.compact hac,2,max momentCost C,hc.trans (le_max_right _ _),?_⟩
  intro x r hr _ _
  refine ⟨Ω,Ω,_,_,μ,μ,inferInstance,inferInstance,
    ⟨build hk h hac x (zero_le_one.trans hr) (le_max_left _ _) ?_⟩⟩
  intro j a ha
  obtain ⟨M,hm,hi,he,hp⟩ := hu (nearest x r) j a ha
  exact ⟨M,hm,hi,he.trans (le_max_right _ _),hp⟩


theorem AiryTransition.growth (hk : AiryTransition μ H K) (h : Scaling μ H)
    (hac : LocalAC μ H) {a τ : ℝ} (ha : 0 < a) (hτ : 0 < τ) (w : ℝ) :
    GrowthMode μ (slope H a τ w) :=
  h.growth ha hτ w (hk.moment h) (hk.unit_law h hac)

end Height

end Kpz.ModeExclusion
