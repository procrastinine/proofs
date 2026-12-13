module

public import Kpz.Profile.WaveSquareConcatenate

/-!
# Uniqueness of one edge from its moments

A countable set of real probes determines a special analytic curve.
All of the real probes are unitary, so the mixed moments on that
set determine the full distribution of the curve.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory Set Filter
open scoped Topology ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Square.Disk.Table

variable {n : ℕ} {A : Edge n}

lemma fixed_value (z : ℂ) : Continuous (fun B : Edge n => value B z) :=
  value_continuous.comp (continuous_id.prodMk continuous_const)

lemma admissible : IsClosed {B : Edge n | Special (value B)} := by
  apply IsSeqClosed.isClosed
  intro f B hf ht
  change ∀ j, Special (value (f j)) at hf
  refine ⟨?_,?_,?_⟩
  · intro z a b
    have hu : TendstoLocallyUniformly (fun j => f j (a,b)) (B (a,b)) atTop :=
      ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp ((tendsto_pi_nhds.mp ht) _)
    have hd (j : ℕ) : Differentiable ℂ (f j (a,b)) := fun w => (hf j).analytic w a b
    exact differentiableOn_univ.mp (hu.tendstoLocallyUniformlyOn.differentiableOn
      (.of_forall fun j => (hd j).differentiableOn) isOpen_univ) z
  · intro z
    exact (isClosed_eq ((fixed_value (n:=n) (conj z)).matrix_conjTranspose.matrix_mul
      (fixed_value z)) continuous_const).mem_of_tendsto ht
        (.of_forall fun j => (hf j).reflect z)
  intro z
  exact (isClosed_eq (fixed_value (n:=n) z).matrix_det continuous_const).mem_of_tendsto ht
    (.of_forall fun j => (hf j).det z)

lemma sample_value (ha : Special (value A)) (i : Channel n) :
    (sample A i : ℂ) = value A (probe i.1) i.2.1 i.2.2 := by
  have he := ha.reflect (probe i.1)
  rw [show conj (probe i.1) = probe i.1 from Complex.conj_ofReal _] at he
  exact project_eq (bounded_entry he _ _)

lemma sample_injective : InjOn sample {B : Edge n | Special (value B)} := by
  intro A hA B hB he
  change Special (value A) at hA
  change Special (value B) at hB
  apply edge_ext
  intro z
  ext i j : 1
  apply congrFun (probe_ext (fun w => hA.analytic w i j) (fun w => hB.analytic w i j) ?_) z
  intro k
  exact (sample_value hA (k,i,j)).symm.trans ((congrArg
    (fun a => (a (k,i,j) : ℂ)) he).trans (sample_value hB (k,i,j)))

theorem same_edge_law {μ ν : Measure (Edge n)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ B ∂μ, Special (value B)) (hν : ∀ᵐ B ∂ν, Special (value B))
    (he : ∀ m : ℕ, ∀ (s : Fin m → Bool) (i : Fin m → Channel n),
      (∫ B, monomial s i (sample B) ∂μ) = ∫ B, monomial s i (sample B) ∂ν) :
    μ = ν := by
  have hm : μ.map sample = ν.map sample := by
    apply law_of_moments
    intro m s i
    rw [integral_map sample_continuous.aemeasurable (continuous_monomial s i).aestronglyMeasurable,
      integral_map sample_continuous.aemeasurable (continuous_monomial s i).aestronglyMeasurable]
    exact he m s i
  have : StandardBorelSpace (Edge n) := standardBorel_of_polish
  ext s hs
  let V := {B : Edge n | Special (value B)}
  let t := sample '' (s ∩ V)
  have ht : MeasurableSet t :=
    (hs.inter admissible.measurableSet).image_of_measurable_injOn sample_continuous.measurable
      (sample_injective.mono inter_subset_right)
  have eq (ρ : Measure (Edge n)) (h : ∀ᵐ x ∂ρ, Special (value x)) : ρ s = ρ.map sample t := by
    rw [Measure.map_apply sample_continuous.measurable ht]
    apply measure_congr
    filter_upwards [h] with A hA
    exact ⟨fun ha => ⟨A,⟨ha,hA⟩,rfl⟩,fun ⟨B,hB,hg⟩ =>
      sample_injective hB.2 hA hg ▸ hB.1⟩
  rw [eq μ hμ,eq ν hν,hm]

end Kpz.Profile.UniformColour.Certificate.Square.Disk.Table
