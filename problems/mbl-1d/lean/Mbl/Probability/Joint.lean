module

public import Mbl.Probability.Concentration

/-!
# Joint probabilities for dependent resonances

A deterministic set of energy comparisons can have different distinguished
fields. If resampling each field leaves the later comparison events unchanged,
the separate interval estimates multiply, even for correlated laws.
-/

@[expose] public section
noncomputable section

open Finset Function MeasureTheory
open scoped ENNReal

namespace Mbl.Probability

variable {I J : Type*} [DecidableEq I] [LinearOrder J]
  {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ]

/-- An ordered list of section estimates. The next event can depend
on all fields except the ones resampled earlier in the list. -/
theorem joint_section_bound {q : J → ℝ → ℝ≥0∞} {i : J → I}
    (hi : ∀ j, ConditionalBound μ (i j) (q j)) {S : J → Set (I → ℝ)}
    (hS : ∀ j, MeasurableSet (S j))
    (hstable : ∀ j k, j < k → ∀ x t, update x (i j) t ∈ S k → x ∈ S k)
    {p : J → ℝ≥0∞}
    (h : ∀ j (x : I → ℝ), ∀ ν : Measure ℝ, IntervalBound ν (q j) →
      ν (update x (i j) ⁻¹' S j) ≤ p j)
    (D : Finset J) : μ (⋂ j ∈ D, S j) ≤ ∏ j ∈ D, p j := by
  induction D using Finset.induction_on_min with
  | empty => simp
  | insert j D hj ih =>
    have hnot : j ∉ D := fun h => lt_irrefl _ (hj j h)
    have he : (⋂ k ∈ insert j D, S k) = S j ∩ ⋂ k ∈ D, S k := by
      ext
      simp
    rw [he, prod_insert hnot]
    refine le_trans ((hi j).section_inter (hS j) (D.measurableSet_biInter fun k _ => hS k)
      ?_ (fun x _ => h j x)) (mul_le_mul_right ih _)
    exact fun x t hx => Set.mem_iInter₂.mpr fun k hk =>
      hstable j k (hj k hk) x t (Set.mem_iInter₂.mp hx k hk)

/-- The lower slope condition for each comparison is needed only between
successful points. Both the slope and the interval law can vary with j. -/
theorem joint_resonance_measure {q : J → ℝ → ℝ≥0∞} {i : J → I}
    (hi : ∀ j, ConditionalBound μ (i j) (q j)) {S : J → Set (I → ℝ)}
    (hS : ∀ j, MeasurableSet (S j))
    (hstable : ∀ j k, j < k → ∀ x t, update x (i j) t ∈ S k → x ∈ S k)
    {F : J → (I → ℝ) → ℝ} {κ δ : J → ℝ} (hκ : ∀ j, 0 < κ j) (hδ : ∀ j, 0 ≤ δ j)
    (hs : ∀ j, SecantOn (F j) (i j) (κ j) (S j))
    (hF : ∀ j x, x ∈ S j → |F j x| ≤ δ j)
    (D : Finset J) :
    μ (⋂ j ∈ D, S j) ≤ ∏ j ∈ D, q j (2 * δ j / κ j) :=
  joint_section_bound hi hS hstable
    (fun j x _ hν => (hs j).section_bound hν (hκ j) (hδ j) (hF j) x) D

end Mbl.Probability
