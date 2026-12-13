import Kpz.Profile.WaveHaarPath

/-!
# An analytic zero set on an orbit of projections
-/

noncomputable section

open Matrix MeasureTheory Filter Set
open scoped Matrix.Norms.L2Operator Topology

namespace Kpz.Profile.Scatter

variable {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]

open scoped ENNReal

private lemma preserves_open_measure {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (R : ℝ → X → X) (hR : ∀ t, MeasurePreserving (R t) μ μ)
    {G : Set X} (hG : MeasurableSet G) (h : ∀ y, y ∈ G ∪ (R 1 ⁻¹' G) →
      ∀ᶠ t in 𝓝[≠] (0:ℝ), R t y ∈ G) :
    μ (G ∪ (R 1 ⁻¹' G)) ≤ μ G := by
  let S := G ∪ (R 1 ⁻¹' G)
  have hs : MeasurableSet S := hG.union ((hR 1).measurable hG)
  let f (t : ℝ) := (R t ⁻¹' G).indicator (1 : X → ℝ≥0∞)
  have hm (t : ℝ) : Measurable (f t) :=
    measurable_const.indicator ((hR t).measurable hG)
  have hv (t : ℝ) : (∫⁻ y, f t y ∂μ) = μ G := by
    unfold f
    rw [lintegral_indicator_one ((hR t).measurable hG),
      (hR t).measure_preimage hG.nullMeasurableSet]
  rw [← lintegral_indicator_one (μ:=μ) hs]
  refine le_trans (lintegral_mono ?_) ((lintegral_liminf_le (u:=𝓝[≠] (0:ℝ)) hm).trans ?_)
  · intro y
    by_cases hy : y ∈ S
    · rw [Set.indicator_of_mem hy]
      have hc : (fun t => f t y) =ᶠ[𝓝[≠] (0:ℝ)] fun _ => 1 :=
        (h y hy).mono fun t ht => Set.indicator_of_mem (show y ∈ R t ⁻¹' G from ht) _
      exact le_of_eq ((liminf_congr hc).trans (liminf_const _)).symm
    · rw [Set.indicator_of_notMem hy]
      exact bot_le
  · simp_rw [hv]
    rw [liminf_const]


private lemma full_orbit {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {G : Set X} (hg : IsOpen G) (h : ∀ᵐ x ∂μ, ∃ R : ℝ → X → X,
      (∀ t, MeasurePreserving (R t) μ μ) ∧ Continuous (R 1) ∧ R 1 x ∈ G ∧
      ∀ y, y ∈ G ∪ R 1 ⁻¹' G → ∀ᶠ t in 𝓝[≠] (0:ℝ), R t y ∈ G) :
    ∀ᵐ x ∂μ, x ∈ G := by
  suffices h' : ∀ᵐ _ ∂μ.restrict Gᶜ, False by
    rw [ae_restrict_iff' hg.measurableSet.compl] at h'
    filter_upwards [h'] with x hx
    exact not_not.mp hx
  filter_upwards [ae_restrict_of_ae h,
    (Measure.support_mem_ae (μ:=μ.restrict Gᶜ))] with x ht hm
  obtain ⟨R,hi,hc,he,hsub⟩ := ht
  have hb := preserves_open_measure R hi hg.measurableSet hsub
  have hx : 0 < (μ.restrict Gᶜ) (R 1 ⁻¹' G) := (Measure.mem_support_iff_forall _).mp hm _
    ((hg.preimage hc).mem_nhds he)
  rw [Measure.restrict_apply (hg.preimage hc).measurableSet,← sdiff_eq] at hx
  have e : R 1 ⁻¹' G \ G = (G ∪ R 1 ⁻¹' G) \ G := by ext; simp
  rw [e,measure_sdiff subset_union_left hg.measurableSet.nullMeasurableSet
    (measure_ne_top _ _),tsub_eq_zero_of_le hb] at hx
  exact (lt_irrefl _ hx)

private lemma nearby {g : ℝ → ℂ} (hg : AnalyticOnNhd ℝ g univ)
    (h : g 0 ≠ 0 ∨ g 1 ≠ 0) : ∀ᶠ t in 𝓝[≠] (0:ℝ), g t ≠ 0 := by
  by_contra! he
  have h' := hg.eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_univ (mem_univ (0:ℝ)) he
  exact h.elim (fun h₀ => h₀ (h' (mem_univ 0))) (fun h₁ => h₁ (h' (mem_univ 1)))

lemma continuous_rotate_single (V : unitaryGroup d ℂ) : Continuous (rotatePlane V) :=
  by
    let A : Plane d → unitaryGroup d ℂ × Plane d := fun T => (V,T)
    have ha : Continuous A := continuous_const.prodMk continuous_id
    change Continuous (Function.uncurry (rotatePlane (d:=d)) ∘ A)
    exact (continuous_rotatePlane (d:=d)).comp ha

theorem orbit_analytic_nonzero (P : Plane d) (f : Plane d → ℂ) (hf : Continuous f)
    (ha : ∀ (u : unitaryGroup d ℂ) (T : Plane d),
      AnalyticOnNhd ℝ (fun r => f (rotatePlane (rotationPath u r) T)) univ)
    {Q : Plane d} (hq : Q ∈ orbit P) (hp : f Q ≠ 0) :
    ∀ᵐ T ∂orbitLaw P, f T ≠ 0 := by
  let G := {T | f T ≠ 0}
  have hg : IsOpen G := isOpen_ne_fun hf continuous_const
  change ∀ᵐ T ∂orbitLaw P, T ∈ G
  apply full_orbit (μ:=orbitLaw P) hg
  refine (orbitLaw_supported P).mono ?_
  intro T ht
  change ∃ v, orbitMap P v = T at ht
  change ∃ w, orbitMap P w = Q at hq
  obtain ⟨V,hV⟩ := ht
  obtain ⟨W,hW⟩ := hq
  let U := W * V⁻¹
  let R := fun t => rotatePlane (rotationPath U t)
  have hi : ∀ t, MeasurePreserving (R t) (orbitLaw P) (orbitLaw P) :=
    fun t => orbitLaw_invariant P (rotationPath U t)
  have hc : Continuous (R 1) :=
    continuous_rotate_single (rotationPath U 1)
  have he : R 1 T = Q := by
    rw [← hV,← hW]
    unfold R orbitMap
    rw [rotationPath_one,← rotatePlane_mul,show U*V=W by simp [U]]
  refine ⟨R,hi,hc,?_,?_⟩
  · rw [he]; exact hp
  intro y hy
  change ∀ᶠ t in 𝓝[≠] (0:ℝ), f (rotatePlane (rotationPath U t) y) ≠ 0
  refine nearby (ha U y) ?_
  rcases hy with hy | hy
  · left
    have h₀ : rotatePlane (rotationPath U 0) y = y := by
      rw [rotationPath_zero]
      apply Subtype.ext
      change rotate 1 y.val = _
      simp [rotate]
    rw [h₀]
    exact hy
  · exact Or.inr hy

end Kpz.Profile.Scatter
