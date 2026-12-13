import Kpz.Headline.TraceWeights
import Kpz.Headline.TraceCoincident

/-!
# Covariance of countable phase laws

The test by one Hermitian probe fixes all signed products. For a symmetric
family it therefore fixes the law on every countable set of labels as
soon as some coordinate is nontrivial almost surely.
-/

noncomputable section

open Set Real Filter MeasureTheory
open scoped Topology ComplexConjugate ENNReal

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

open Kpz.Headline.Static.Torus Kpz.Profile.Scatter

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : Ω → ℝ × ℝ → ℂ}
  {n : ℕ} [NeZero n] {Q : SquareMatrix n} {c b : ℝ} {ι : Type}

/-- Invariance under simultaneous conjugation of the coordinates. -/
def Symmetric (μ : Measure Ω) (F : Ω → ℝ × ℝ → ℂ) : Prop :=
  ∃ R : Ω → Ω, MeasurePreserving R μ μ ∧ ∀ y z, F (R y) z = conj (F y z)

lemma Symmetric.moved (h : Symmetric μ F) (c b : ℝ) :
    Symmetric μ (moved c b F) := by
  obtain ⟨R,hR,hr⟩ := h
  exact ⟨R,hR,fun y z => hr y _⟩

def signs (F : Ω → ℝ × ℝ → ℂ) (s : ι → RowLabel) (y : Ω) (i : ι) :=
  F y ((s i).r,(s i).v)

lemma signs_measurable (hf : ∀ z, Measurable (fun y => F y z)) (s : ι → RowLabel) :
    Measurable (signs F s) := Measurable.of_eval fun _ => hf _

private def tuple (hu : ∀ y z, ‖F y z‖ = 1) (s : ι → RowLabel) (y : Ω) : Points ι :=
  fun i => ⟨signs F s y i,by simp [signs,hu]⟩

private lemma tuple_measurable (hu : ∀ y z, ‖F y z‖ = 1)
    (hf : ∀ z, Measurable (fun y => F y z)) (s : ι → RowLabel) :
    Measurable (tuple hu s) := Measurable.of_eval fun _ => (hf _).subtype_mk

variable [Countable ι] {s : ι → RowLabel}

private lemma Symmetric.reverse (h : Symmetric μ F) (hu : ∀ y z, ‖F y z‖ = 1)
    (hf : ∀ z, Measurable (fun y => F y z)) (s : ι → RowLabel) :
    (μ.map (tuple hu s)).map Kpz.Headline.Static.Torus.reverse = μ.map (tuple hu s) := by
  obtain ⟨R,hR,hr⟩ := h
  have he : Kpz.Headline.Static.Torus.reverse ∘ tuple hu s = tuple hu s ∘ R := by
    funext y i
    exact Subtype.ext (hr y _).symm
  rw [Measure.map_map reverse_continuous.measurable (tuple_measurable hu hf s),he,
    ← Measure.map_map (tuple_measurable hu hf s) hR.measurable,hR.map_eq]

private lemma tuple_nontrivial (hu : ∀ y z, ‖F y z‖ = 1)
    (hf : ∀ z, Measurable (fun y => F y z))
    (ha : ∀ᵐ y ∂μ, ∃ i, signs F s y i ≠ 1) :
    ∀ᵐ z ∂μ.map (tuple hu s), ∃ i, values z i ≠ 1 := by
  have hA : MeasurableSet {z : Points ι | ∃ i, values z i ≠ 1} := by
    simp only [ofPred_exists]
    exact MeasurableSet.iUnion fun i =>
      (isClosed_eq (continuous_subtype_val.comp (continuous_apply i)) continuous_const).measurableSet.compl
  exact (ae_map_iff (tuple_measurable hu hf s).aemeasurable hA).mpr ha

theorem Classical.signs_of_nontrivial (h : Classical μ F Q) (hr : Regular μ F)
    (hs : Symmetric μ F) (hw : ∀ i, (s i).r ≤ 1) (hc : 0 < c) (b : ℝ)
    (hw' : ∀ i, c*(s i).r ≤ 1) (ha : ∀ᵐ y ∂μ, ∃ i, signs F s y i ≠ 1)
    (ha' : ∀ᵐ y ∂μ, ∃ i, signs (moved c b F) s y i ≠ 1) :
    μ.map (signs (moved c b F) s) = ENNReal.ofReal (c^2) • μ.map (signs F s) := by
  let U := tuple hr.unit s
  have hu' : ∀ y z, ‖moved c b F y z‖ = 1 := fun y _ => hr.unit y _
  have hf' : ∀ z, Measurable (fun y => moved c b F y z) := fun _ => hr.measurable _
  let V := tuple hu' s
  have hm : Measurable U := tuple_measurable _ hr.measurable _
  have hm' : Measurable V := tuple_measurable _ hf' _
  have he (L M : List ι) := h.lists hr L M hw hc b hw'
  have hP : μ.map V = ENNReal.ofReal (c^2) • μ.map U := by
    apply determine_nontrivial _ _ ((hs.moved c b).reverse hu' hf' s) _
      (tuple_nontrivial hu' hf' ha') _
    · intro L M
      rw [integral_smul_measure,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,
        integral_map hm'.aemeasurable (loss_continuous L M).aestronglyMeasurable,
        integral_map hm.aemeasurable (loss_continuous L M).aestronglyMeasurable]
      exact (he L M).2.2
    · intro L M
      rw [integrable_map_measure (loss_continuous L M).aestronglyMeasurable hm'.aemeasurable]
      exact (he L M).2.1
    · intro L M
      apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
      rw [integrable_map_measure (loss_continuous L M).aestronglyMeasurable hm.aemeasurable]
      exact (he L M).1
    · rw [Measure.map_smul _ reverse_continuous.measurable.aemeasurable,
        hs.reverse hr.unit hr.measurable s]
    · exact (tuple_nontrivial hr.unit hr.measurable ha).filter_mono
        (Measure.ae_smul_measure_le _)
  have hv : Measurable (values (ι := ι)) :=
    Measurable.of_eval fun i => measurable_subtype_coe.comp (measurable_pi_apply i)
  have h' := congrArg (Measure.map values) hP
  rw [Measure.map_smul _ hv.aemeasurable,Measure.map_map hv hm,Measure.map_map hv hm'] at h'
  exact h'

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
