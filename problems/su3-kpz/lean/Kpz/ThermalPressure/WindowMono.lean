import Kpz.ThermalPressure.RowWindow

/-!
# Windows on smaller measures

Every bound in a window is an upper bound on an integral of a nonnegative
function, or on the total mass. Passing to a smaller measure keeps all of
them, provided the chord functions are integrable for the larger measure.
This applies to a spectral law weighted by a density at most one on the
momentum interval of a window.
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators ENNReal

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
  {F : Ω → ℂ → ℂ} {T B : ℝ}

lemma PhaseEnergy.mono (h : PhaseEnergy μ F T B) (hle : ν ≤ μ) : PhaseEnergy ν F T B := by
  refine ⟨h.closed,h.large,h.phase,h.measurable,fun z hz => ?_⟩
  obtain ⟨hi,hb⟩ := h.energy z hz
  exact ⟨hi.mono_measure hle,(integral_mono_measure hle
    (ae_of_all _ fun w => Angle.energy_nonneg _ _) hi).trans hb⟩

lemma RegularRow.mono (h : RegularRow μ F) (hle : ν ≤ μ) : RegularRow ν F := fun T hT => by
  obtain ⟨B,hB⟩ := h T hT
  exact ⟨B,hB.mono hle⟩

lemma SquareBound.measure_mono {f : Ω → ℂ} {K : ℝ} (h : SquareBound μ f K) (hle : ν ≤ μ) :
    SquareBound ν f K :=
  ⟨h.nonneg,h.measurable,h.integrable.mono_measure hle,(integral_mono_measure hle
    (ae_of_all _ fun _ => sq_nonneg _) h.integrable).trans h.budget⟩

namespace RowSum

variable {d : ℕ} {G : RowIndex d → Ω → ℂ → ℂ} {M R D : ℝ}

/-- A window on a finite measure gives the same window on any smaller measure. -/
theorem Window.mono [IsFiniteMeasure μ] (hw : Window μ G M R D T B) (hle : ν ≤ μ) (hB : 1 ≤ B) :
    Window ν G M R D T B := by
  have hm : ν.real Set.univ ≤ μ.real Set.univ :=
    ENNReal.toReal_mono (measure_ne_top μ _) (hle _)
  have hs : PhaseEnergy.slope ν B ≤ PhaseEnergy.slope μ B := by
    have := Real.log_nonneg hB
    unfold PhaseEnergy.slope
    gcongr
  refine ⟨hw.radius,hw.cost,by linarith [hw.mass],by linarith [hw.slope],hw.aperture,
    fun i => (hw.regular i).mono hle,fun i hi => (hw.energy i hi).mono hle,
    fun i hi x hx => (hw.size i hi x hx).measure_mono hle,
    fun i hi x hx => (hw.horizontal i hi x hx).measure_mono hle,
    fun i hi x hx => (hw.derivative i hi x hx).measure_mono hle,fun i hi x hx t ht => ?_⟩
  have he := hw.energy i hi
  have ht' : |t| < 1 := by rw [abs_of_pos ht.1]; exact ht.2.trans_lt he.closed
  have hmeas : Measurable (fun w => ‖PhaseEnergy.conjugatePair (G i w) t x - 1‖^2) :=
    ((((PhaseEnergy.pair_measurable he.measurable t).comp
      (measurable_const.prodMk measurable_id)).sub measurable_const).norm.pow_const 2)
  have hint : Integrable (fun w => ‖PhaseEnergy.conjugatePair (G i w) t x - 1‖^2) μ := by
    refine (integrable_const (4:ℝ)).mono' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => ?_)
    have h₁ := norm_sub_le (PhaseEnergy.conjugatePair (G i w) t x) 1
    rw [PhaseEnergy.paired_unit (he.phase w) x ht',norm_one] at h₁
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg (PhaseEnergy.conjugatePair (G i w) t x - 1)]
  exact (integral_mono_measure hle (ae_of_all _ fun w => sq_nonneg _) hint).trans
    (hw.chord i hi x hx t ht)

end RowSum

/-- A density at most one that vanishes off a set gives a measure below the restriction. -/
lemma withDensity_le_restrict {ψ : Ω → ℝ≥0∞} {s : Set Ω} (hs : MeasurableSet s)
    (hψ : ∀ w, ψ w ≤ 1) (hz : ∀ w ∉ s, ψ w = 0) : μ.withDensity ψ ≤ μ.restrict s := by
  refine Measure.le_iff.mpr fun A hA => ?_
  rw [withDensity_apply _ hA,Measure.restrict_apply hA,← lintegral_indicator_one (hA.inter hs)]
  rw [← lintegral_indicator hA]
  refine lintegral_mono fun w => ?_
  by_cases hw : w ∈ A
  · by_cases hw' : w ∈ s
    · simp [Set.indicator,hw,hw',hψ w]
    · simp [Set.indicator,hw,hw',hz w hw']
  · simp [Set.indicator,hw]

/-- A density at most one gives a measure below the original one. -/
lemma withDensity_le_self {ψ : Ω → ℝ≥0∞} (hψ : ∀ w, ψ w ≤ 1) : μ.withDensity ψ ≤ μ := by
  refine Measure.le_iff.mpr fun A hA => ?_
  rw [withDensity_apply _ hA]
  calc ∫⁻ w in A, ψ w ∂μ ≤ ∫⁻ _ in A, 1 ∂μ := lintegral_mono fun w => hψ w
    _ = μ A := by simp

end Kpz.ThermalPressure
