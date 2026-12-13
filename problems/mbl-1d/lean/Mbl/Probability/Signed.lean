module

public import Mbl.Probability.LevelCode

/-!
# Signed occupation frequencies

Each ternary coefficient is a difference of two indicators. Two copies
of the occupation representation per system therefore control all sign
patterns at once. A finite union over coordinate words also tests every
mixed derivative up to a prescribed order.
-/

@[expose] public section
noncomputable section

open Finset Matrix MeasureTheory
open scoped ENNReal

namespace Mbl.Probability.Occupied

open Jet

universe u

variable {I τ α : Type*} [Fintype I] [DecidableEq I] [Fintype τ]
    {J : τ → Type u} [∀ a, Fintype (J a)] [∀ a, DecidableEq (J a)]
    (P : ∀ a, SpectralBlock I (J a)) (r : τ → I → ℝ)

def signWeights (b : ∀ a, J a → ℤ) := fun a i => (b a i : ℝ)

def signed (b : ∀ a, J a → ℤ) (x : I → ℝ) :=
  combination P r (signWeights b) x

def Valid (b : ∀ a, J a → ℤ) (x : I → ℝ) : Prop :=
  ∀ a i, |b a i| ≤ 1 ∧ (b a i ≠ 0 → (P a).SimpleAt x i)

/-- The one-particle dimensions can differ between systems. -/
def signedDim (J : τ → Type u) [∀ a, Fintype (J a)] := 2 ^ (2 * ∑ a, Fintype.card (J a))

private def weights (l : Bool) : ℝ := if l then 1 else -1

private lemma weights_ne : ∃ l, weights l ≠ 0 := ⟨true, one_ne_zero⟩

omit [Fintype I] [Fintype τ] in
private lemma admissible_signWeights {b : ∀ a, J a → ℤ} {x : I → ℝ} (h : Valid P b x) :
    Admissible P weights (signWeights b) x := by
  refine ⟨fun a i hi => (h a i).2 (fun hb => hi (by simp [signWeights, hb])), ?_⟩
  intro a i
  have ha := abs_le.mp (h a i).1
  have ht : b a i = -1 ∨ b a i = 0 ∨ b a i = 1 := by omega
  rcases ht with h₁ | h₁ | h₁
  · exact ⟨{false}, by simp [weights, signWeights, h₁]⟩
  · exact ⟨∅, by simp [signWeights, h₁]⟩
  · exact ⟨{true}, by simp [weights, signWeights, h₁]⟩

omit [Fintype I] [Fintype τ] in
lemma regular_signWeights {b : ∀ a, J a → ℤ} {x : I → ℝ} (h : Valid P b x) :
    Regular P (signWeights b) x := (admissible_signWeights P h).1

omit [∀ a, DecidableEq (J a)] in
private lemma dim_weights : copyDim J (Fintype.card Bool) = signedDim J := by
  simp [copyDim, signedDim]

variable [Fintype α] [LinearOrder α] {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ]
    {q : ℝ → ℝ≥0∞}

/-- Simultaneously over every ternary pattern. The scalar shifts can
involve all the same fields as the matrices. -/
theorem signed_mixed_measure (d : α → I) (S : Finset α) (hS : S.Nonempty)
    (hμ : ∀ j ∈ S, ConditionalBound μ (d j) q) (c : ℝ)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    μ {x | ∃ b, Valid P b x ∧ |signed P r b x - c| ≤ δ ∧
      η ≤ |mixed (axes d) (signed P r b) S x|} ≤
      2 * totalCost (signedDim J) S.card * q (8 * (δ / η) ^ (S.card : ℝ)⁻¹) := by
  rw [← dim_weights]
  refine (measure_mono ?_).trans (combination_mixed_measure P r weights_ne d S hS hμ c hδ hη)
  rintro x ⟨b,hb,hg,hr⟩
  exact ⟨signWeights b,admissible_signWeights P hb,hg,hr⟩

/-- The event that one of the signed frequencies is close to c and has
a large coordinate derivative of order k. -/
def Detected (k : ℕ) (c δ η : ℝ) : Set (I → ℝ) :=
  {x | ∃ d : Fin k → I, ∃ b, Valid P b x ∧ |signed P r b x - c| ≤ δ ∧
    η ≤ |mixed (axes d) (signed P r b) univ x|}

private lemma detected_subset (k : ℕ) (c δ η : ℝ) :
    Detected P r k c δ η ⊆ CombinationDetected P r weights k c δ η := by
  rintro x ⟨d,b,hb,hg,hr⟩
  exact ⟨d,signWeights b,admissible_signWeights P hb,hg,hr⟩

theorem signed_order_measure {k : ℕ} (hk : 0 < k) (hμ : ∀ i, ConditionalBound μ i q)
    (c : ℝ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    μ (Detected P r k c δ η) ≤ (Fintype.card I : ℝ≥0∞) ^ k *
      (2 * totalCost (signedDim J) k * q (8 * (δ / η) ^ (k : ℝ)⁻¹)) := by
  rw [← dim_weights]
  exact (measure_mono (detected_subset P r k c δ η)).trans
    (combination_order_measure P r weights_ne hk hμ c hδ hη)

/-- One estimate tests all derivative orders from 1 through k. At energy
resolution η aᵏ the cost of the interval estimate is q(8a), independent
of the sizes of the individual spectral gaps. -/
theorem signed_orders_measure (k : ℕ) (hμ : ∀ i, ConditionalBound μ i q)
    (c : ℝ) {a η : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hη : 0 < η) :
    μ (⋃ j ∈ Icc 1 k, Detected P r j c (η * a ^ k) η) ≤
      (∑ j ∈ Icc 1 k, (Fintype.card I : ℝ≥0∞) ^ j *
        (2 * totalCost (signedDim J) j)) * q (8 * a) := by
  rw [← dim_weights]
  refine (measure_mono ?_).trans (combination_orders_measure P r weights_ne k hμ c ha ha' hη)
  exact Set.iUnion₂_mono fun j _ => detected_subset P r j c _ η

end Mbl.Probability.Occupied
