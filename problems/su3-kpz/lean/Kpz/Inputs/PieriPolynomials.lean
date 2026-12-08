import Kpz.Inputs.PieriShapes
import Kpz.Inputs.PieriCasimir
import Kpz.Rows.Finite.Interchange

/-! The two Casimir polynomials for symmetric powers and the defining representation. -/

noncomputable section
attribute [local instance 100] LieRing.ofAssociativeRing
open TauCeti YoungDiagram Polynomial Finset
open scoped TensorProduct

namespace Kpz.Inputs

open Kpz.Rows.Finite

theorem rowShape_height (t : ℕ) : (rowShape t).colLen 0 ≤ 1 := by
  simp [rowShape]; split <;> omega

/-- For a diagram of at most three rows the trace-form Casimir is the value used by the row model. -/
theorem shapeCasimir_three_rows {d : ℕ} {μ : YoungDiagram}
    (hd : μ.colLen 0 ≤ d) (h3 : ∀ i, 3 ≤ i → μ.rowLen i = 0) :
    shapeCasimir d μ = casV d (μ.rowLen 0) (μ.rowLen 1) (μ.rowLen 2) := by
  let f (i : ℕ) : ℂ := (μ.rowLen i : ℂ) * ((μ.rowLen i : ℂ) + d - 1 - 2 * i)
  change (∑ i : Fin d, f i) = _
  rw [Fin.sum_univ_eq_sum_range f]
  have hs : ∑ i ∈ range d, f i = ∑ i ∈ range 3, f i := by
    rcases Nat.le_total d 3 with h | h
    · apply Finset.sum_subset (range_mono h)
      intro i _ hi
      simp only [mem_range, not_lt] at hi
      simp [f, rowLen_eq_zero_of_colLen_le (hd.trans hi)]
    · symm
      apply Finset.sum_subset (range_mono h)
      intro i _ hi
      simp only [mem_range, not_lt] at hi
      simp [f, h3 i hi]
  rw [hs]
  simp [Finset.sum_range_succ, f, casV]
  ring

private theorem eval_nodP_zero {d n k : ℕ} {S : Finset ℕ} (hk : k ∈ S) :
    (nodP d n S).eval (casV d (n-k) k 0) = 0 := by
  classical
  rw [nodP, eval_prod]
  exact Finset.prod_eq_zero hk (by simp)

private theorem eval_boxP_added {d n l : ℕ} {μ ν : YoungDiagram}
    (hν : ν.colLen 0 ≤ d) (h0 : μ.rowLen 0 = n-l) (h1 : μ.rowLen 1 = l)
    (h2 : ∀ i, 2 ≤ i → μ.rowLen i = 0) (T : LRTableau μ ν (rowShape 1)) :
    (boxP d n l).eval (shapeCasimir d ν) = 0 := by
  obtain ⟨c, hc, rfl⟩ := singleBox_shape T
  have height : μ.colLen 0 ≤ 2 := by
    by_contra! h
    have := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr h)
    simp [h2 2 le_rfl] at this
  have hr := hc.fst_le_colLen_zero.trans height
  rw [shapeCasimir_three_rows hν (fun i hi => by
    rw [hc.rowLen_addCell, ite_eq_right (by omega), h2 i (by omega)])]
  have h2' := h2 2 le_rfl
  rcases (show c.1 = 0 ∨ c.1 = 1 ∨ c.1 = 2 by omega) with h | h | h <;>
    simp [boxP, hc.rowLen_addCell, h, h0, h1, h2']

theorem row_casimir_annihilator {d s t : ℕ} (hd : 1 ≤ d) :
    aeval (casimirOp d (ShapeModule d (rowShape s) ⊗[ℂ] ShapeModule d (rowShape t)))
      (nodP d (s+t) (icS s t)) = 0 := by
  apply lr_annihilator ((rowShape_height _).trans hd) ((rowShape_height _).trans hd)
  intro ν hn T
  obtain ⟨l, hl, h0, h1, h2⟩ := twoRow_shape T
  rw [shapeCasimir_three_rows hn (fun i hi => h2 i (by omega)), h0, h1, h2 2 le_rfl]
  apply eval_nodP_zero
  simpa [icS] using Nat.lt_succ_of_le hl

theorem row_joint_casimir_annihilator {d s t l : ℕ} (hd : 1 ≤ d) :
    (aeval (casimirOp d ((ShapeModule d (rowShape s) ⊗[ℂ] ShapeModule d (rowShape t)) ⊗[ℂ]
      ShapeModule d (rowShape 1))) (boxP d (s+t) l)).comp
        (TensorProduct.map (aeval (casimirOp d (ShapeModule d (rowShape s) ⊗[ℂ]
            ShapeModule d (rowShape t))) (nodP d (s+t) ((icS s t).erase l)))
          (LinearMap.id (R := ℂ) (M := ShapeModule d (rowShape 1)))) = 0 := by
  apply lr_joint_annihilator ((rowShape_height _).trans hd) ((rowShape_height _).trans hd)
    ((rowShape_height _).trans hd)
  intro ν hn T
  obtain ⟨k, hk, h0, h1, h2⟩ := twoRow_shape T
  by_cases hl : k = l
  · rw [hl] at h0 h1
    exact Or.inr fun τ ht U => eval_boxP_added ht h0 h1 h2 U
  · left
    rw [shapeCasimir_three_rows hn (fun i hi => h2 i (by omega)), h0, h1, h2 2 le_rfl]
    apply eval_nodP_zero
    exact Finset.mem_erase.mpr ⟨hl, by simpa [icS] using Nat.lt_succ_of_le hk⟩

end Kpz.Inputs
