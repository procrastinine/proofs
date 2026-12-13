import Gacs.ProductBound

/-!
# Toom's product bound does not imply Gács's perturbation condition

A two-point counterexample with a deterministic initial configuration. Alphabet `Bool`, identity
rule. With probability `1 - ε²` nothing ever happens (`quiet`). With probability `ε²` site `0`
flips at the first step and, one step later, site `5` flips (`loud`); afterwards the identity
rule is followed. The only violated updates are `(0,0)` and `(1,5)`, they occur together with
probability `ε²`, so every finite set `A` of updates is entirely violated with probability at
most `ε ^ |A|`. But conditionally on seeing site `0` in state `true` at time `1` (an event about
the input window of the update `(1,5)`), that update is violated with probability `1 > ε`.

`ProductBounded` controls joint probabilities of faults only; Gács's condition controls the
conditional probability of a fault given the past and the current input.
-/

open MeasureTheory
open scoped ENNReal

namespace Gacs.Converse

/-- The identity rule. -/
def idRule : Rule Bool := fun _ c _ => c

/-- The all-`false` history. -/
def quiet : History ℤ Bool := fun _ _ => false

/-- Site `0` is `true` from time `1` on, site `5` is `true` from time `2` on. -/
def loud : History ℤ Bool := fun t x => decide ((x = 0 ∧ 1 ≤ t) ∨ (x = 5 ∧ 2 ≤ t))

theorem violSet_quiet : violSet idRule.step quiet = ∅ := by
  ext ⟨t, x⟩
  simp [violSet, violSetT, Rule.step, idRule, quiet]

theorem violSet_loud : violSet idRule.step loud = {(0, 0), (1, 5)} := by
  ext ⟨t, x⟩
  simp only [violSet, violSetT, Rule.step, idRule, loud, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff, Prod.mk.injEq, ne_eq, decide_eq_decide]
  omega

/-- The law `(1 - ε²) δ_quiet + ε² δ_loud`. -/
noncomputable def law (ε : ℝ≥0∞) : Measure (History ℤ Bool) :=
  (1 - ε ^ 2) • Measure.dirac quiet + ε ^ 2 • Measure.dirac loud

theorem law_apply (ε : ℝ≥0∞) (B : Set (History ℤ Bool)) :
    law ε B = (1 - ε ^ 2) * B.indicator 1 quiet + ε ^ 2 * B.indicator 1 loud := by
  simp [law, Measure.dirac_apply]

theorem isProbabilityMeasure_law {ε : ℝ≥0∞} (hε : ε ≤ 1) : IsProbabilityMeasure (law ε) :=
  ⟨by rw [law_apply]; simpa using tsub_add_cancel_of_le (pow_le_one' hε 2)⟩

theorem ae_law_zero (ε : ℝ≥0∞) : ∀ᵐ η ∂law ε, η 0 = fun _ => false := by
  have hl : loud 0 = fun _ => false := by
    funext x
    simp [loud]
  have hq : quiet 0 = fun _ => false := rfl
  rw [ae_iff, law_apply]
  simp [hq, hl]

theorem productBounded_law {ε : ℝ≥0∞} (hε : ε ≤ 1) :
    ProductBounded (fun _ => idRule.step) ε (law ε) := by
  classical
  intro A
  rw [law_apply]
  rcases A.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · simpa using (tsub_add_cancel_of_le (pow_le_one' hε 2)).le
  · have hq : quiet ∉ {η | ∀ p ∈ A, p ∈ violSetT (fun _ => idRule.step) η} := by
      intro h
      have : p ∈ violSet idRule.step quiet := h p hp
      rw [violSet_quiet] at this
      exact this
    rw [Set.indicator_of_notMem hq, mul_zero, zero_add]
    by_cases hl : loud ∈ {η | ∀ p ∈ A, p ∈ violSetT (fun _ => idRule.step) η}
    · rw [Set.indicator_of_mem hl]
      simp only [Pi.one_apply, mul_one]
      have hsub : A ⊆ {(0, 0), (1, 5)} := by
        intro q hq'
        have : q ∈ violSet idRule.step loud := hl q hq'
        rw [violSet_loud] at this
        simpa using this
      have hcard : A.card ≤ 2 := (Finset.card_le_card hsub).trans Finset.card_le_two
      exact pow_le_pow_right_of_le_one' hε hcard
    · rw [Set.indicator_of_notMem hl]
      simp

theorem not_gacsPerturbation_law {ε : ℝ≥0∞} (h0 : ε ≠ 0) (h1 : ε < 1) :
    ¬GacsPerturbation idRule ε (law ε) := by
  intro h
  have key := h 1 (-1) 8 {5}
    (by intro x hx; rw [Finset.mem_singleton] at hx; subst hx; norm_num)
    (loud 1) Set.univ (@MeasurableSet.univ _ (past 1))
  have hq : quiet ∉ cyl 1 (window (-1) 8) (loud 1) := by
    intro hc
    have := hc 0 (by simp [window])
    simp [quiet, loud] at this
  have hl : loud ∈ cyl 1 (window (-1) 8) (loud 1) := fun _ _ => rfl
  have hf : loud ∈ faultyAt idRule 1 {5} := by
    intro x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    rw [violSet_loud]
    simp
  have hq1 : quiet ∉ faultyAt idRule 1 {5} ∩ (Set.univ ∩ cyl 1 (window (-1) 8) (loud 1)) :=
    fun hmem => hq hmem.2.2
  have hq2 : quiet ∉ Set.univ ∩ cyl 1 (window (-1) 8) (loud 1) := fun hmem => hq hmem.2
  have hl1 : loud ∈ faultyAt idRule 1 {5} ∩ (Set.univ ∩ cyl 1 (window (-1) 8) (loud 1)) :=
    ⟨hf, trivial, hl⟩
  have hl2 : loud ∈ Set.univ ∩ cyl 1 (window (-1) 8) (loud 1) := ⟨trivial, hl⟩
  rw [law_apply, law_apply, Set.indicator_of_notMem hq1, Set.indicator_of_notMem hq2,
    Set.indicator_of_mem hl1, Set.indicator_of_mem hl2] at key
  simp only [Finset.card_singleton, pow_one, mul_zero, zero_add, Pi.one_apply, mul_one] at key
  have hδ0 : ε ^ 2 ≠ 0 := pow_ne_zero 2 h0
  have hδt : ε ^ 2 ≠ ∞ := ENNReal.pow_ne_top h1.ne_top
  have h2 : (1 : ℝ≥0∞) * ε ^ 2 ≤ ε * ε ^ 2 := by simpa using key
  exact absurd ((ENNReal.mul_le_mul_iff_left hδ0 hδt).1 h2) (not_le.2 h1)

/-- **`ProductBounded` does not imply `GacsPerturbation`.** For every `0 < ε < 1` there is a
probability law on histories of the identity rule, started from the all-`false` configuration,
that satisfies Toom's product bound with parameter `ε` but is not a trajectory of Gács's
`ε`-perturbation (v2 form, hence not of the v1 form either). -/
theorem productBounded_not_imp_gacsPerturbation {ε : ℝ≥0∞} (h0 : ε ≠ 0) (h1 : ε < 1) :
    ∃ μ : Measure (History ℤ Bool), IsProbabilityMeasure μ ∧ (∀ᵐ η ∂μ, η 0 = fun _ => false) ∧
      ProductBounded (fun _ => idRule.step) ε μ ∧ ¬GacsPerturbation idRule ε μ :=
  ⟨law ε, isProbabilityMeasure_law h1.le, ae_law_zero ε, productBounded_law h1.le,
    not_gacsPerturbation_law h0 h1⟩

end Gacs.Converse
