module

public import Mbl.Probability.Disorder
public import Mathlib.Topology.Instances.Matrix

/-!
# Probability of visible near pairs in a correlated matrix model

We prove measurability of the bad event by projecting a σ-compact set of
eigenvector data. Thus no selection or continuity of individual eigenvectors
is needed to apply the one-coordinate concentration bound.
-/

@[expose] public section
noncomputable section

open Finset Matrix MeasureTheory
open scoped ENNReal

namespace Mbl.Probability

variable {ι : Type*} [Fintype ι]

/-- In a real parameter space, a test for two eigenvectors, made with any
continuous matrix observable, defines a measurable event. -/
theorem measurableSet_visible {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [T2Space X] [OpensMeasurableSpace X] [SigmaCompactSpace X]
    {H B : X → Matrix ι ι ℂ} (hH : Continuous H) (hB : Continuous B) (δ η : ℝ) :
    MeasurableSet {x | Visible (H x) (B x) δ η} := by
  let E := ℝ × (ι → ℂ)
  let W := X × E × E
  let a : W → ℝ := fun y => y.2.1.1
  let p : W → ι → ℂ := fun y => y.2.1.2
  let b : W → ℝ := fun y => y.2.2.1
  let z : W → ι → ℂ := fun y => y.2.2.2
  let K : W → Matrix ι ι ℂ := fun y => H y.1
  let T : W → Matrix ι ι ℂ := fun y => B y.1
  have ha : Continuous a := continuous_snd.fst.fst
  have hp : Continuous p := continuous_snd.fst.snd
  have hb : Continuous b := continuous_snd.snd.fst
  have hz : Continuous z := continuous_snd.snd.snd
  have hK : Continuous K := hH.comp continuous_fst
  have hT : Continuous T := hB.comp continuous_fst
  let C : Set W := {y |
    star (p y) ⬝ᵥ p y = 1 ∧ K y *ᵥ p y = (a y : ℂ) • p y ∧
    star (z y) ⬝ᵥ z y = 1 ∧ K y *ᵥ z y = (b y : ℂ) • z y ∧
    |a y - b y| ≤ δ ∧ star (p y) ⬝ᵥ z y = 0 ∧
    (η ≤ ‖elem (p y) (T y) (p y) - elem (z y) (T y) (z y)‖ ∨
      η ≤ ‖elem (p y) (T y) (z y)‖)}
  have hC : IsClosed C := by
    dsimp only [C, elem]
    refine IsClosed.and (isClosed_eq ?_ continuous_const)
      (IsClosed.and (isClosed_eq ?_ ?_) (IsClosed.and (isClosed_eq ?_ continuous_const)
      (IsClosed.and (isClosed_eq ?_ ?_) (IsClosed.and (isClosed_le ?_ continuous_const)
      (IsClosed.and (isClosed_eq ?_ continuous_const) ?_)))))
    all_goals try fun_prop
    rw [Set.ofPred_or]
    exact (isClosed_le continuous_const (by fun_prop)).union
      (isClosed_le continuous_const (by fun_prop))
  have hid : {x | Visible (H x) (B x) δ η} = Prod.fst '' C := by
    ext x
    constructor
    · rintro ⟨p₁, z₁, hg, ho, hv⟩
      exact ⟨(x, (p₁.energy,p₁.vec), (z₁.energy,z₁.vec)),
        ⟨p₁.unit, p₁.eigen, z₁.unit, z₁.eigen, hg, ho, hv⟩, rfl⟩
    · rintro ⟨⟨y,⟨a',p'⟩,⟨b',z'⟩⟩, ⟨hu, he, hu', he', hg, ho, hv⟩, rfl⟩
      exact ⟨⟨a',p',hu,he⟩, ⟨b',z',hu',he'⟩, hg, ho, hv⟩
  have hs := IsSigmaCompact.image continuous_fst
    (isSigmaCompact_univ.of_isClosed_subset hC (Set.subset_univ C))
  obtain ⟨K', hK', hu⟩ := hs
  rw [hid, ← hu]
  exact MeasurableSet.iUnion fun m => (hK' m).measurableSet

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ] {q : ℝ → ℝ≥0∞}

/-- A bound for one random coordinate. The base matrix and the perturbing
direction are allowed to depend on all other coordinates. -/
theorem coordinate_pair_measure {i : I} (hi : ConditionalBound μ i q)
    {H B : (I → ℝ) → Matrix ι ι ℂ} (hH : Continuous H) (hB : Continuous B)
    (hA : ∀ x, (H x).IsHermitian) (hT : ∀ x, (B x).IsHermitian)
    (hline : ∀ x t, H (Function.update x i t) =
      H (Function.update x i 0) + (t : ℂ) • B x)
    (hconst : ∀ x t, B (Function.update x i t) = B x)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    μ {x | Visible (H x) (B x) δ η} ≤
      2 * (Fintype.card ι : ℝ≥0∞) ^ 2 * q (8 * δ / η) := by
  apply hi.section_bound (measurableSet_visible hH hB δ η)
  intro x ν hν
  refine le_trans (measure_mono ?_) <| affine_pair_measure
    _ _ (hA (Function.update x i 0)) (hT x) hν hδ hη
  intro t ht
  change Visible (H (Function.update x i t)) (B (Function.update x i t)) δ η at ht
  rw [hline, hconst] at ht
  exact ht

end Mbl.Probability

