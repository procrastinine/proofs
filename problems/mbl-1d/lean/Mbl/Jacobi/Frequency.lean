module

public import Mbl.Jacobi.FieldDetection

/-!
# Small values of signed frequencies

A fixed list of affine systems shares the same disorder. We sum over
all signed subsets in all the systems, allowing coefficients to depend
on the disorder. One system must pass the two-site test at the measured
point. No test is required elsewhere along the resampling lines.
-/

@[expose] public section
noncomputable section

open Finset MeasureTheory
open scoped ENNReal

namespace Mbl.Jacobi

open Probability Probability.Jet Probability.Occupied

variable {I τ : Type*} [Fintype I] [DecidableEq I] [Fintype τ] {m : τ → ℕ}
    (B : ∀ a, SpectralBlock I (Fin (m a))) (r : τ → I → ℝ)
    {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ] {Q : ℝ → ℝ≥0∞}

/-- The three allowed coefficients of a signed sum. -/
def ternary : Finset ℝ := {-1, 0, 1}

lemma ternary_card : ternary.card = 3 := by
  norm_num [ternary, card_insert_of_notMem]

theorem signed_detection {d : ∀ a, Fin (m a) → ℤ} {ξ : I → ℝ} {η : ℝ}
    (h : Valid B d ξ) (hs : Selectable B (signWeights d) ternary 4 η ξ) (hη : 0 ≤ η) :
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ 6 ∧ ∃ a : Fin k → I, η < |mixed (axes a) (signed B r d) univ ξ| :=
  hs.detect B r (regular_signWeights B h) (by rw [ternary_card]) hη

/-- Simultaneous bound over all signed frequencies that pass the
single-block test. The other blocks can have arbitrary Hermitian
slopes and need only be simple on the occupied labels. -/
theorem signed_frequency_measure (hμ : ∀ i, ConditionalBound μ i Q)
    (c : ℝ) {a η : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hη : 0 < η) :
    μ {ξ | ∃ d, Valid B d ξ ∧ |signed B r d ξ - c| ≤ η * a ^ 6 ∧
      Selectable B (signWeights d) ternary 4 η ξ} ≤
      (∑ j ∈ Icc 1 6, (Fintype.card I : ℝ≥0∞) ^ j *
        (2 * totalCost (signedDim (fun a => Fin (m a))) j)) * Q (8 * a) := by
  refine (measure_mono ?_).trans (signed_orders_measure B r 6 hμ c ha ha' hη)
  rintro ξ ⟨d,hd,hg,hs⟩
  obtain ⟨k,hk,hk',w,hw⟩ := signed_detection B r hd hs hη.le
  exact Set.mem_iUnion₂.mpr ⟨k, mem_Icc.mpr ⟨by omega, hk'⟩, w, d, hd, hg, hw.le⟩

end Mbl.Jacobi
