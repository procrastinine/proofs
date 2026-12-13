import Gacs.SparseProb

/-!
# The minimum size of a non-sparse set

In a level-`k` window the minimum number of faults that can violate
sparsity is exactly `2^k` when the spatial scale ratio is at least five.
A construction in one time slice attains the minimum. Its probability
under the product bound also shows why the strict estimate with the
printed exponent of Lemma 4.1 is restricted to positive levels.
-/

open MeasureTheory
open scoped ENNReal

namespace Gacs

variable {T P w k : ℕ} {I : Set (ℤ × ℤ)}

/-- Removing a rectangle of width `3 w P^k` can touch at most one of the
two smaller windows at the left and right of a span of width `5 w P^k`. -/
theorem exists_minimal_obstruction (hT : 0 < T) (hP : 5 ≤ P) (hw : 0 < w)
    (hI : IsWindow T P w k I) :
    ∃ F : Finset (ℤ × ℤ), ↑F ⊆ I ∧ F.card = 2 ^ k ∧
      ¬Sparse T P w k F ∧ ∀ p ∈ F, ∀ q ∈ F, p.1 = q.1 := by
  suffices ∀ a b : ℤ, ∃ F : Finset (ℤ × ℤ),
      (∀ p ∈ F, p.1 = a ∧ b ≤ p.2 ∧ p.2 < b + sUnit P w k) ∧
      F.card = 2 ^ k ∧ ¬ Sparse T P w k F by
    obtain ⟨a, b, rfl⟩ := isWindow_iff.mp hI
    obtain ⟨F, hf, hc, hs⟩ := this a b
    refine ⟨F, ?_, hc, hs, fun p hp q hq => (hf p hp).1.trans (hf q hq).1.symm⟩
    intro p hp
    obtain ⟨h, h', h''⟩ := hf p hp
    exact ⟨h.ge, h ▸ lt_add_of_pos_right _ (tUnit_pos hT hw k), h', h''⟩
  clear hI
  have hP0 : 0 < P := by omega
  induction k with
  | zero =>
    intro a b
    refine ⟨{(a,b)}, ?_, by simp, by simp [sparse_zero]⟩
    intro p hp
    rw [Finset.mem_singleton] at hp
    subst p
    exact ⟨rfl, le_rfl, lt_add_of_pos_right _ (sUnit_pos hP0 hw 0)⟩
  | succ k ih =>
    intro a b
    let L := sUnit P w k
    have hl : 0 < L := sUnit_pos hP0 hw k
    have hwide : 5 * L ≤ sUnit P w (k+1) := by
      rw [sUnit_succ]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hP) hl.le
    obtain ⟨F, hf, hc, hs⟩ := ih a b
    obtain ⟨G, hg, hd, ht⟩ := ih a (b + 4 * L)
    have hdis : Disjoint F G := by
      rw [Finset.disjoint_left]
      intro p hp hq
      have h1 : p.2 < b + L := (hf p hp).2.2
      have h2 := (hg p hq).2.1
      omega
    have hrow : ∀ p ∈ F ∪ G,
        p.1 = a ∧ b ≤ p.2 ∧ p.2 < b + sUnit P w (k+1) := by
      intro p hp
      rcases Finset.mem_union.mp hp with h | h
      · obtain ⟨h1, h2, h3⟩ := hf p h
        change p.2 < b + L at h3
        exact ⟨h1, h2, by omega⟩
      · obtain ⟨h1, h2, h3⟩ := hg p h
        change p.2 < b + 4 * L + L at h3
        exact ⟨h1, by omega, by omega⟩
    refine ⟨F ∪ G, hrow, by rw [Finset.card_union_of_disjoint hdis, hc, hd, pow_succ, mul_two], ?_⟩
    let J := {p : ℤ × ℤ | a ≤ p.1 ∧ p.1 < a + tUnit T w (k+1) ∧
                            b ≤ p.2 ∧ p.2 < b + sUnit P w (k+1)}
    have hj : IsWindow T P w (k+1) J := isWindow_iff.mpr ⟨a,b,rfl⟩
    have hj' : (↑(F ∪ G) : Set (ℤ × ℤ)) ⊆ J := by
      intro p hp
      obtain ⟨h1, h2, h3⟩ := hrow p hp
      exact ⟨h1.ge, h1 ▸ lt_add_of_pos_right _ (tUnit_pos hT hw _), h2, h3⟩
    intro h
    obtain ⟨W, ⟨z, rfl⟩, hsmall⟩ := sparse_succ.mp h J hj
    rw [Set.inter_eq_self_of_subset_left hj', translate_box] at hsmall
    by_cases hz : b + L ≤ z.2
    · apply hs
      refine hsmall.mono ?_
      intro p hp
      have h1 : p.2 < b + L := (hf p hp).2.2
      exact ⟨Finset.mem_union_left _ hp, fun hh => (not_le.mpr (h1.trans_le hz)) hh.2.2.1⟩
    · apply ht
      refine hsmall.mono ?_
      intro p hp
      refine ⟨Finset.mem_union_right _ hp, fun hh => ?_⟩
      have h1 := (hg p hp).2.1
      have h2 := hh.2.2.2
      have h3 : ((↑(3 * w : ℕ) : ℤ) * (P : ℤ)^k) = 3 * L := by
        unfold L sUnit
        push_cast
        ring
      omega

/-- No set smaller than the preceding construction can violate sparsity in the window. -/
theorem card_ge_of_not_sparse (hT : 0 < T) (hP : 0 < P) (hw : 0 < w)
    (hI : IsWindow T P w k I) (F : Finset (ℤ × ℤ))
    (hsub : (↑F : Set (ℤ × ℤ)) ⊆ I) (h : ¬Sparse T P w k F) :
    2 ^ k ≤ F.card := by
  have ht := exists_tile_of_window hT hP hw hI
  obtain ⟨W, _, hall, hc⟩ := exists_witness hT hP hw k I ht
  obtain ⟨G, hg, hgf⟩ := hc F hsub h
  rw [← (hall G hg).1]
  exact Finset.card_le_card (fun _ hp => hgf hp)

/-- The power `2^k` is attained by a product-bounded law.
In particular at level zero even strict inequality with `ρ` fails. -/
theorem exists_product_sparsity_lower (hT : 0 < T) (hP : 5 ≤ P) (hw : 0 < w)
    (hI : IsWindow T P w k I) {ρ : ℝ≥0∞} (hρ : ρ ≤ 1) :
    ∃ (μ : Measure Bool) (E : Bool → Set (ℤ × ℤ)), IsProbabilityMeasure μ ∧
      (∀ H : Finset (ℤ × ℤ), μ {ω | (↑H : Set (ℤ × ℤ)) ⊆ E ω} ≤ ρ ^ H.card) ∧
      μ {ω | ¬Sparse T P w k (E ω ∩ I)} = ρ ^ 2 ^ k := by
  classical
  obtain ⟨F, hF, hc, hs, _⟩ := exists_minimal_obstruction hT hP hw hI
  let q := ρ ^ 2 ^ k
  let μ := (1 - q) • Measure.dirac false + q • Measure.dirac true
  let E : Bool → Set (ℤ × ℤ) := fun b => if b then ↑F else ∅
  have hm (A : Set Bool) : μ A = (1 - q) * A.indicator 1 false + q * A.indicator 1 true := by
    simp [μ]
  have hq : 1 - q + q = 1 := tsub_add_cancel_of_le (pow_le_one' hρ _)
  refine ⟨μ, E, ⟨by rw [hm]; simpa using hq⟩, ?_, ?_⟩
  · intro H
    rw [hm]
    rcases H.eq_empty_or_nonempty with rfl | h
    · simpa using hq.le
    have hn : false ∉ {b | (↑H : Set (ℤ × ℤ)) ⊆ E b} := by
      obtain ⟨p, hp⟩ := h
      exact fun hf => (hf hp : p ∈ E false)
    rw [Set.indicator_of_notMem hn, mul_zero, zero_add]
    by_cases ht : true ∈ {b | (↑H : Set (ℤ × ℤ)) ⊆ E b}
    · rw [Set.indicator_of_mem ht, Pi.one_apply, mul_one]
      have hsub : H ⊆ F := fun p hp => ht hp
      exact pow_le_pow_right_of_le_one' hρ ((Finset.card_le_card hsub).trans_eq hc)
    · rw [Set.indicator_of_notMem ht, mul_zero]
      exact zero_le
  · rw [hm]
    have hf : false ∉ {b | ¬Sparse T P w k (E b ∩ I)} := by
      simp only [E, Bool.false_eq_true, ↓reduceIte, Set.empty_inter, Set.mem_ofPred_eq,
        sparse_empty, not_true, not_false_eq_true]
    have ht : true ∈ {b | ¬Sparse T P w k (E b ∩ I)} := by
      simpa only [E, ↓reduceIte, Set.mem_ofPred_eq, Set.inter_eq_self_of_subset_left hF] using hs
    rw [Set.indicator_of_notMem hf, Set.indicator_of_mem ht, mul_zero, zero_add,
      Pi.one_apply, mul_one]

end Gacs
