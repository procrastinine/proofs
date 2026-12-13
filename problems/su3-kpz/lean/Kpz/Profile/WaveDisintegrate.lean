module

public import Kpz.Profile.WaveCyclicAction
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-!
# Conditioning the countable representation on a real coordinate

Keep the real coordinate as the first component and append countably
many continuous evaluations. The resulting law has a regular conditional
probability kernel. Its L² representation realizes the whole cyclic
orbit and has jointly measurable multipliers for parameterized rows.
-/
@[expose] public section

noncomputable section

open Filter Topology Set MeasureTheory WeakDual
open scoped ComplexConjugate InnerProductSpace CompactlySupported ENNReal

namespace Kpz.Profile.Cut

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]


variable {ρ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)} {e : H}


open ProbabilityTheory
open scoped ProbabilityTheory

abbrev PhaseCoordinates := ℕ → ℂ

variable {a : ℕ → C(X,ℂ)} {k : X → ℝ} {ν : Measure ℝ}
  [IsProbabilityMeasure (cyclicLaw ρ e)]

theorem DenseCoordinates.disintegrate (ha : DenseCoordinates ρ e a)
    (hk : MeasurePreserving k (cyclicLaw ρ e) ν) :
    ∃ (κ : Kernel ℝ PhaseCoordinates), IsMarkovKernel κ ∧
      Nonempty (CyclicSpectrum ρ e (ν ⊗ₘ κ) (fun x => (k x,evaluations a x))) := by
  let p := fun x => (k x,evaluations a x)
  have hp : Measurable p := hk.measurable.prodMk (measurable_evaluations a)
  let μ := (cyclicLaw ρ e).map p
  have he : μ.fst = ν := by
    rw [Measure.fst,show μ = _ from rfl,Measure.map_map measurable_fst hp]
    exact hk.map_eq
  refine ⟨μ.condKernel,inferInstance,cyclicSpectrum_exists ⟨hp,?_⟩ ?_⟩
  · have h := μ.disintegrate μ.condKernel
    rw [he] at h
    exact h.symm
  intro f
  obtain ⟨F,hF,h⟩ := ha.represent (fun _ : Unit => f) stronglyMeasurable_const
  exact ⟨fun y => F (y.2,()),hF.comp (measurable_snd.prodMk measurable_const),h ()⟩

variable {Y : Type*} [MeasurableSpace Y]

theorem DenseCoordinates.unit_family (ha : DenseCoordinates ρ e a)
    (f : Y → C(X,ℂ)) (hm : StronglyMeasurable fun y => ρ (f y) e)
    (hu : ∀ y x, ‖f y x‖ = 1) (k : X → ℝ) :
    ∃ F : (ℝ × PhaseCoordinates) × Y → ℂ, Measurable F ∧ (∀ p, ‖F p‖ = 1) ∧
      ∀ y, ∀ᵐ x ∂cyclicLaw ρ e, F ((k x,evaluations a x),y) = f y x := by
  obtain ⟨G,hg,he⟩ := ha.represent f hm
  let L (p : (ℝ × PhaseCoordinates) × Y) := G (p.1.2,p.2)
  have hl : Measurable L :=
    hg.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  refine ⟨fun p => if ‖L p‖ = 1 then L p else 1,
    Measurable.ite (measurableSet_eq_fun hl.norm measurable_const) hl measurable_const,?_,?_⟩
  · intro p
    dsimp only
    split
    · assumption
    · exact norm_one
  intro y
  filter_upwards [he y] with x hx
  unfold L
  dsimp only
  rw [hx,hu,ite_eq_left rfl]

end Kpz.Profile.Cut
