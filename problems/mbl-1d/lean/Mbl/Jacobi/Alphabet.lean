module

public import Mbl.Jacobi.FieldDetection

/-!
# Arbitrary finite sets of coefficients

Any real alphabet can be realized with one copy per nonzero letter.
The first estimate also permits a shorter list of generators when
several coefficients are sums of the same few weights. Only the
selected block needs the stated bound on its number of letters.
-/

@[expose] public section
noncomputable section

open Finset MeasureTheory
open scoped ENNReal

namespace Mbl.Jacobi

open Probability Probability.Jet Probability.Occupied

variable {I τ κ : Type*} [Fintype I] [DecidableEq I] [Fintype τ] {m : τ → ℕ}
    (B : ∀ a, SpectralBlock I (Fin (m a))) (r : τ → I → ℝ)
    {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ] {Q : ℝ → ℝ≥0∞}

theorem frequency_measure [Fintype κ] [DecidableEq κ] {w : κ → ℝ} (hw : ∃ j, w j ≠ 0)
    (hμ : ∀ i, ConditionalBound μ i Q)
    (q : ℕ) (c : ℝ) {a η : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hη : 0 < η) :
    μ {ξ | ∃ d, Admissible B w d ξ ∧ |combination B r d ξ - c| ≤ η * a ^ (q+2) ∧
      ∃ s, q + 2 = 2 * s.card ∧ Selectable B d s q η ξ} ≤
      (∑ j ∈ Icc 1 (q+2), (Fintype.card I : ℝ≥0∞) ^ j *
        (2 * totalCost (copyDim (fun a => Fin (m a)) (Fintype.card κ)) j)) * Q (8 * a) := by
  refine (measure_mono ?_).trans (combination_orders_measure B r hw (q+2) hμ c ha ha' hη)
  rintro ξ ⟨d,hd,hg,s,hq,hs⟩
  obtain ⟨k,hk,hk',z,hz⟩ := hs.detect B r hd.1 hq hη.le
  exact Set.mem_iUnion₂.mpr ⟨k, mem_Icc.mpr ⟨by omega, hk'⟩, z, d, hd, hg, hz.le⟩

theorem alphabet_frequency_measure (s : Finset ℝ) (hs : ∃ j ∈ s, j ≠ 0)
    (hμ : ∀ i, ConditionalBound μ i Q)
    (c : ℝ) {a η : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hη : 0 < η) :
    μ {ξ | ∃ d, Regular B d ξ ∧ (∀ j i, d j i ∈ s) ∧
      |combination B r d ξ - c| ≤ η * a ^ (2*s.card) ∧
      Selectable B d s (2*s.card - 2) η ξ} ≤
      (∑ j ∈ Icc 1 (2*s.card), (Fintype.card I : ℝ≥0∞) ^ j *
        (2 * totalCost (copyDim (fun a => Fin (m a)) (s.erase 0).card) j)) * Q (8 * a) := by
  obtain ⟨y,hy,hy'⟩ := hs
  have hq : 2*s.card - 2 + 2 = 2*s.card := by
    have hh := card_pos.mpr (show s.Nonempty from ⟨y,hy⟩)
    omega
  let w := fun z : (s.erase 0) => z.val
  have hw : ∃ z, w z ≠ 0 := ⟨⟨y,mem_erase.mpr ⟨hy',hy⟩⟩,hy'⟩
  have hc := frequency_measure B r hw hμ (2*s.card - 2) c ha ha' hη
  rw [hq, Fintype.card_coe] at hc
  refine (measure_mono ?_).trans hc
  rintro ξ ⟨d,hd,hl,hg,hs⟩
  refine ⟨d,⟨hd,?_⟩,hg,s,rfl,hs⟩
  intro j i
  by_cases hz : d j i = 0
  · exact ⟨∅,by simp [hz]⟩
  · exact ⟨{⟨d j i,mem_erase.mpr ⟨hz,hl j i⟩⟩},by simp [w]⟩

end Mbl.Jacobi
