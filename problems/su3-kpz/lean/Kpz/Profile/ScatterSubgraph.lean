import Kpz.Profile.ScatterCoupling

/-!
# Sampling a finite density by a subgraph

Adding a real coordinate lets several densities use one dominating
law. A mark is retained when the new coordinate lies below its
density. The normalization of a finite measure also handles zero
total mass, which always gives an empty Poisson sample.
-/

noncomputable section

open Set MeasureTheory Filter
open scoped NNReal

namespace Kpz.Profile.Scatter

variable {Y : Type*} [MeasurableSpace Y]

lemma mass_normalize [Nonempty Y] (ρ : FiniteMeasure Y) :
    (ρ : Measure Y) = ρ.mass • (ρ.normalize : Measure Y) := by
  have h := congrArg (fun F : FiniteMeasure Y => (F : Measure Y)) ρ.self_eq_mass_smul_normalize
  exact h.trans (FiniteMeasure.toMeasure_smul _ _)

lemma mass_normalize_real [Nonempty Y] (ρ : FiniteMeasure Y) (s : Set Y) :
    (ρ.mass : ℝ) * (ρ.normalize : Measure Y).real s = (ρ : Measure Y).real s := by
  rw [mass_normalize ρ, measureReal_nnreal_smul_apply]

lemma mass_normalize_integral [Nonempty Y] (ρ : FiniteMeasure Y) (f : Y → ℝ) :
    (ρ.mass : ℝ) * (∫ y, f y ∂(ρ.normalize : Measure Y)) = ∫ y, f y ∂(ρ : Measure Y) := by
  rw [mass_normalize ρ, integral_smul_nnreal_measure]
  rfl

def under (g : Y → ℝ) : Set (Y × ℝ) := regionBetween 0 g univ

omit [MeasurableSpace Y] in
lemma under_iff {y : Y} {z : ℝ} {g : Y → ℝ} :
    (y,z) ∈ under g ↔ 0 < z ∧ z < g y := by simp [under, regionBetween]

lemma under_measurable {g : Y → ℝ} (hg : Measurable g) : MeasurableSet (under g) :=
  measurableSet_regionBetween measurable_const hg MeasurableSet.univ

omit [MeasurableSpace Y] in
lemma under_mono {f g : Y → ℝ} (h : ∀ y, f y ≤ g y) : under f ⊆ under g := by
  rintro ⟨y,z⟩ hp
  rw [under_iff] at hp ⊢
  exact ⟨hp.1, hp.2.trans_le (h y)⟩

structure Density (μ : Measure Y) (g : Y → ℝ) : Prop where
  measurable : Measurable g
  nonneg : ∀ y, 0 ≤ g y
  integrable : Integrable g μ

namespace Density

variable {μ : Measure Y} {g f : Y → ℝ} (h : Density μ g)

include h

lemma mono (hf : Measurable f) (hp : ∀ y, 0 ≤ f y) (hg : ∀ y, f y ≤ g y) :
    Density μ f :=
  ⟨hf, hp, h.integrable.mono' hf.aestronglyMeasurable (.of_forall fun y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hp y)]; exact hg y)⟩

variable [SigmaFinite μ]

lemma volume : μ.prod MeasureTheory.volume (under g) = ENNReal.ofReal (∫ y, g y ∂μ) := by
  have hz : IntegrableOn (0 : Y → ℝ) univ μ := by simp
  have he := volume_regionBetween_eq_integral hz h.integrable.integrableOn MeasurableSet.univ
    (fun y _ => h.nonneg y)
  simpa [under] using he

lemma real_volume : (μ.prod MeasureTheory.volume).real (under g) = ∫ y, g y ∂μ := by
  rw [measureReal_def, h.volume, ENNReal.toReal_ofReal (integral_nonneg h.nonneg)]

def law (h : Density μ g) : FiniteMeasure (Y × ℝ) :=
  ⟨(μ.prod MeasureTheory.volume).restrict (under g),
    isFiniteMeasure_restrict.mpr (by rw [h.volume]; exact ENNReal.ofReal_ne_top)⟩

lemma integral_mass [Nonempty Y] : (h.law.mass : ℝ) = ∫ y, g y ∂μ := by
  have h₀ := mass_normalize_real h.law univ
  rw [probReal_univ, mul_one] at h₀
  rw [h₀]
  exact (measureReal_restrict_apply_univ _).trans h.real_volume

lemma integral (F : Y → ℝ) (hm : Measurable F) {L : ℝ} (hb : ∀ y, |F y| ≤ L) :
    (∫ p, F p.1 ∂(h.law : Measure (Y × ℝ))) = ∫ y, g y * F y ∂μ := by
  have hi : Integrable (fun p : Y × ℝ => F p.1) (h.law : Measure (Y × ℝ)) :=
    (integrable_const L).mono' (hm.comp measurable_fst).aestronglyMeasurable
      (.of_forall fun p => by rw [Real.norm_eq_abs]; exact hb _)
  have hu := under_measurable h.measurable
  have hi' : Integrable ((under g).indicator (fun p => F p.1)) (μ.prod MeasureTheory.volume) :=
    (integrable_indicator_iff hu).mpr hi
  change (∫ p in under g, F p.1 ∂μ.prod MeasureTheory.volume) = _
  rw [← integral_indicator hu, integral_prod _ hi']
  refine integral_congr_ae (.of_forall fun y => ?_)
  have he : (fun z => (under g).indicator (fun p => F p.1) (y, z)) =
      (Ioo 0 (g y)).indicator (fun _ => F y) := by
    funext z
    simp [Set.indicator, under_iff, mem_Ioo]
  dsimp only
  rw [he, integral_indicator_const _ measurableSet_Ioo, Real.volume_real_Ioo, sub_zero,
    max_eq_left (h.nonneg y), smul_eq_mul]

end Density

end Kpz.Profile.Scatter
