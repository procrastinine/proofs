module

public import Mbl.Intervals.Success
public import Mbl.Limits.CutGrid

/-!
# From simultaneous success to repeated searches

Earlier failures on disjoint intervals are exterior observations for
the next trial. This gives the one-step conditional inequality for
charge-transfer estimates without assuming independence either across
lengths or within a sequence of trials.
-/

@[expose] public section

noncomputable section

namespace Mbl.Intervals

open MeasureTheory Finset Mbl.Probability.Front
open scoped Topology

open Mbl.Limits.CutScale
open scoped Function

variable {Ω X : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {σ : X → MeasurableSpace Ω} {E : ℕ → ℕ → Set Ω} {S : ℕ → Set X}
    {l : ℕ} {p : ℝ}

/-- A successful interval test after failures on the first j intervals
still has conditional probability at least p, in the cross-multiplied
form valid even when the earlier failure event is null. -/
theorem miss_step (hσ : ∀ i, σ i ≤ mΩ)
    (hl : ∀ j, MeasurableSet[localSpace σ (S j)] (E l j))
    (hd : Pairwise (Disjoint on S))
    (hp : ∀ j, LocalLower σ P (S j) (E l j) p) (j : ℕ) :
    P.real (miss E l (j+1)) ≤ (1-p) * P.real (miss E l j) := by
  have hm : MeasurableSet[localSpace σ (S j)ᶜ] (miss E l j) := by
    simp only [miss,Set.ofPred_forall,← Set.compl_ofPred,Set.ofPred_mem_eq]
    apply MeasurableSet.iInter
    intro k
    apply MeasurableSet.iInter
    intro hk
    have hh : S k ⊆ (S j)ᶜ := fun _ h₁ h₂ => Set.disjoint_left.mp (hd (ne_of_lt hk)) h₁ h₂
    exact localSpace_mono hh _ (hl k).compl
  refine le_trans (measureReal_mono ?_)
    ((hp j).failure (localSpace_le hσ _ _ (hl j)) hm)
  intro ω hω
  exact ⟨hω j (Nat.lt_succ_self _),fun k hk => hω k (Nat.lt_succ_of_lt hk)⟩

/-- The success parameter λ² from the long-interval theorem gives a
single exponentially tailed search budget at every admissible length. -/
theorem search_grid {T : ℝ} {l₀ : ℕ} (hl₀ : 0 < l₀)
    {U : ℕ → ℕ → Set X} (hσ : ∀ i, σ i ≤ mΩ)
    (hl : ∀ k j, MeasurableSet[localSpace σ (U k j)] (E k j))
    (hd : ∀ k, l₀ ≤ k → Pairwise (Disjoint on U k))
    (hp : ∀ k, l₀ ≤ k → ∀ j, LocalLower σ P (U k j) (E k j)
      (Real.exp (-(Real.exp (-T)^2*k)))) :
    ∃ Y : Ω → ℝ, Measurable Y ∧ (∀ ω, 0 ≤ Y ω) ∧
      (∃ K : ℝ, 0 < K ∧ ∀ u : ℝ, 1 ≤ u → P.real {ω | u < Y ω} ≤ K * Real.exp (-u)) ∧
      ∀ᵐ ω ∂P, ∀ k : ℕ, l₀ ≤ k →
        ∃ j : ℕ, ω ∈ E k j ∧ (j+1 : ℝ)*k ≤
          Y ω * (k : ℝ)^2 * Real.exp (Real.exp (-T)^2*k) := by
  refine grid (by positivity) hl₀ (fun k j => localSpace_le hσ _ _ (hl k j)) ?_
  intro k hk j
  rw [neg_mul]
  exact miss_step hσ (hl k) (hd k hk) (hp k hk) j

end Mbl.Intervals
