import Kpz.Profile.LimitExcluded

/-!
# Null sets for finite Poisson samples

The intensity can have mass zero. Bounding the expected number of
forbidden indices and ordered pairs makes it unnecessary to choose
the law of a mark in that case.
-/
noncomputable section
open Set MeasureTheory
namespace Kpz.Profile.Gauge

variable {X : Type*} [MeasurableSpace X] [Nonempty X]

theorem sample_null (ρ : FiniteMeasure X) {U : Set X} {V : Set (X × X)}
    (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hu : (ρ:Measure X) U = 0) (hv : ((ρ:Measure X).prod ρ) V = 0) :
    ∀ᵐ σ ∂sampleLaw ρ.mass (ρ.normalize:Measure X), σ ∉ excluded U V := by
  rw [ae_iff]
  simp only [not_not, ofPred_mem_eq]
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  refine le_antisymm ((sample_excluded ρ.mass _ hU hV).trans ?_) measureReal_nonneg
  by_cases h : ρ = 0
  · simp [h]
  rw [ρ.toMeasure_normalize_eq_of_ne_zero h, measureReal_def, measureReal_def,
    Measure.prod_smul_left, Measure.prod_smul_right]
  simp [hu,hv]

theorem sample_avoids (ρ : FiniteMeasure X) {v : X → ℝ} (hm : Measurable v)
    (ha : ∀ t, ∀ᵐ x ∂(ρ:Measure X), v x ≠ t)
    {good : Set X} (hg : MeasurableSet good) (hp : ∀ᵐ x ∂(ρ:Measure X), x ∈ good)
    {α : Type*} [Finite α] (u : α → ℝ) :
    ∀ᵐ σ ∂sampleLaw ρ.mass (ρ.normalize:Measure X),
      (∀ i : Fin σ.1, σ.2 i ∈ good) ∧
      Function.Injective (fun i : Fin σ.1 => v (σ.2 i)) ∧
      ∀ (i : Fin σ.1) (j : α), v (σ.2 i) ≠ u j := by
  let U := goodᶜ ∪ v ⁻¹' Set.range u
  let V := {p : X × X | v p.2 = v p.1}
  have hU : MeasurableSet U :=
    hg.compl.union (hm (Set.finite_range u).measurableSet)
  have hV : MeasurableSet V := measurableSet_eq_fun (hm.comp measurable_snd)
    (hm.comp measurable_fst)
  have hu : (ρ:Measure X) U = 0 := by
    suffices h : ∀ᵐ x ∂(ρ:Measure X), x ∉ U by simpa only [ae_iff,not_not,ofPred_mem_eq] using h
    filter_upwards [hp,ae_all_iff.mpr (fun j => ha (u j))] with x hx hj
    rintro (h|⟨j,he⟩)
    · exact h hx
    exact hj j he.symm
  have hv : ((ρ:Measure X).prod ρ) V = 0 := by
    suffices h : ∀ᵐ p ∂((ρ:Measure X).prod ρ), p ∉ V by
      simpa only [ae_iff,not_not,ofPred_mem_eq] using h
    exact (Measure.ae_prod_iff_ae_ae hV.compl).mpr (.of_forall fun x => ha (v x))
  filter_upwards [sample_null ρ hU hV hu hv] with σ hσ
  exact ⟨fun i => by
      by_contra h
      exact hσ (.inl ⟨i,i.isLt,.inl h⟩),
    fun {i j} he => by
      by_contra hn
      exact hσ (.inr ⟨i,i.isLt,j,j.isLt,fun h => hn (Fin.ext h),he.symm⟩),
    fun i j he => hσ (.inl ⟨i,i.isLt,.inr ⟨j,he.symm⟩⟩)⟩

end Kpz.Profile.Gauge
