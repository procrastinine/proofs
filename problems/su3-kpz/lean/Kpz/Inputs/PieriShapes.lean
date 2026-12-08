import TauCeti.Combinatorics.Young.Rect
import TauCeti.Combinatorics.Young.Diagram
import TauCeti.Combinatorics.Young.LittlewoodRichardson.Basic
import TauCeti.Combinatorics.Young.Addable

/-! The two-row and added-box shapes seen by the total Casimir. -/

namespace Kpz.Inputs
open TauCeti

abbrev rowShape (s : ℕ) := YoungDiagram.rect 1 s

/-- Entries of a Littlewood–Richardson tableau with one-row content are zero. -/
private theorem rowContent_zero {lam ν : YoungDiagram} {t : ℕ}
    (T : LRTableau lam ν (rowShape t)) {i j : ℕ}
    (h₁ : lam.rowLen i ≤ j) (h₂ : j < ν.rowLen i) : T.1 i j = 0 := by
  have h := T.1.apply_lt_colLen_zero_of_content_le
    (ν := rowShape t) (fun k => (congrFun T.2.1 k).le) h₁ h₂
  simp only [rowShape, YoungDiagram.colLen_rect] at h
  split_ifs at h <;> omega

/-- Horizontal-strip interlacing follows directly from column strictness. -/
theorem rowContent_interlaces {lam ν : YoungDiagram} {t : ℕ}
    (T : LRTableau lam ν (rowShape t)) (i : ℕ) : ν.rowLen (i+1) ≤ lam.rowLen i := by
  by_contra! h
  let j := lam.rowLen i
  have ho : (i+1, j) ∈ ν := YoungDiagram.mem_iff_lt_rowLen.mpr h
  have hi : (i, j) ∉ lam := by simp [YoungDiagram.mem_iff_lt_rowLen, j]
  have hlt := T.1.col_strict (Nat.lt_succ_self i) hi ho
  have hbot : T.1 (i+1) j = 0 := rowContent_zero T (lam.rowLen_anti i (i+1) (by omega)) h
  rw [hbot] at hlt
  exact Nat.not_lt_zero _ hlt

/-- The two possible row lengths after tensoring two symmetric powers. -/
theorem twoRow_shape {ν : YoungDiagram} {s t : ℕ}
    (T : LRTableau (rowShape s) ν (rowShape t)) :
    ∃ l ≤ min s t, ν.rowLen 0 = s+t-l ∧ ν.rowLen 1 = l ∧
      ∀ i, 2 ≤ i → ν.rowLen i = 0 := by
  have h₂ := rowContent_interlaces T 1
  have h₁ := rowContent_interlaces T 0
  have h₀ := YoungDiagram.rowLen_le_of_le T.1.le 0
  simp [rowShape] at h₀ h₁ h₂
  have hcol : ν.colLen 0 ≤ 2 := by
    by_contra! h
    have hc := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr h)
    omega
  have hcard := ν.card_eq_sum_range_rowLen hcol
  rw [T.card_eq] at hcard
  simp [rowShape, Finset.sum_range_succ] at hcard
  refine ⟨_, le_min h₁ (by omega), by omega, rfl, ?_⟩
  intro i hi
  exact Nat.eq_zero_of_le_zero ((ν.rowLen_anti 2 i hi).trans_eq h₂)

/-- Tensoring a diagram with the defining representation adds exactly one cell. -/
theorem singleBox_shape {lam ν : YoungDiagram} (T : LRTableau lam ν (rowShape 1)) :
    ∃ c, lam.IsAddable c ∧ ν = lam.addCell c := by
  classical
  have hsub := YoungDiagram.cells_subset_iff.mpr T.1.le
  have hcard : (ν.cells \ lam.cells).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub]
    change ν.card - lam.card = 1
    simp [T.card_eq, rowShape]
  obtain ⟨c, he⟩ := Finset.card_eq_one.mp hcard
  have hall (k : ℕ × ℕ) : (k ∈ ν ∧ k ∉ lam) ↔ k = c := by
    simpa [Finset.mem_sdiff] using (congrArg (fun A : Finset (ℕ × ℕ) => k ∈ A) he).to_iff
  have hmem := (hall c).2 rfl
  have hadd : lam.IsAddable c := by
    refine ⟨hmem.2, fun k hk => ?_⟩
    by_contra h
    exact hk.ne ((hall k).1 ⟨ν.isLowerSet hk.le hmem.1, h⟩)
  refine ⟨c, hadd, ?_⟩
  apply le_antisymm
  · intro k hk
    rw [hadd.mem_addCell_iff]
    by_cases h : k ∈ lam
    · exact Or.inl h
    · exact Or.inr ((hall k).1 ⟨hk, h⟩)
  · exact lam.addCell_le_iff.mpr ⟨T.1.le, hmem.1⟩

end Kpz.Inputs
