import Kpz.Profile.ScatterAdjacentChannels
import Kpz.Profile.ScatterProductKernel

/-!
# Fusion for the concrete real rectangular rows

Extend real rows to the boundary of the rectangle array by the
identity operator. With that convention the same two-term identity
holds for every positive width and every height strictly between
zero and the site dimension.
-/

noncomputable section

open Kpz.Setting Kpz.Rows Kpz.LaxFamily

namespace Kpz.Profile.Cut

open Scatter

variable {n d : ℕ} [NeZero d] (S : Kpz.LaxFamily.Setting n d) (hS : IsDefiningSU S)

def realRow (a s : ℕ) (u : ℝ) : Hs d →L[ℂ] Hs d :=
  if h : 1 ≤ a ∧ a < d ∧ 1 ≤ s then
    rectangularRows S hS (⟨a-1,by omega⟩,s-1) u
  else 1

lemma realRow_index (i : RowIndex d) (u : ℝ) :
    realRow S hS (i.1.val+1) (i.2+1) u = rectangularRows S hS i u := by
  rw [realRow, dite_eq_left ⟨Nat.succ_pos _, row_height_lt i, Nat.succ_pos _⟩]
  rfl

lemma realRow_boundary {a s : ℕ} (hb : a = 0 ∨ d ≤ a ∨ s = 0) (u : ℝ) :
    realRow S hS a s u = 1 := by
  rw [realRow, dite_eq_right (by omega)]

lemma extended_realRow {a s : ℕ} (ha : a ≤ d) (hr : 1 ≤ s+a) (u : ℝ) :
    ((exteriorRectangle ha s).extendedGate S hS ha hr u).Trow = realRow S hS a s u := by
  by_cases hb : a = 0 ∨ a = d ∨ s = 0
  · rw [RectangleModule.boundary_row _ _ _ _ _ hb, realRow_boundary S hS (by omega)]
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
  rw [realRow, dite_eq_left (by omega)]
  rfl

set_option maxHeartbeats 1000000 in
theorem paired_fusion (i : RowIndex d) (u : ℝ) :
    let a := i.1.val+1
    let s := i.2+1
    pairedRows i u 1 (by simp) =
      (1-(verticalWeight d a s:ℂ)) •
        (realRow S hS a (s-1) u * realRow S hS a (s+1) u) +
      (verticalWeight d a s:ℂ) •
        (realRow S hS (a-1) s u * realRow S hS (a+1) s u) := by
  let a := i.1.val+1
  let s := i.2+1
  have ha : a < d := row_height_lt i
  have h := (exteriorRectangle (row_height i) s).adjacent_rows S hS
    (Nat.succ_pos _) ha (Nat.succ_pos _)
    (exteriorRectangle ha.le (s+1)) (exteriorRectangle ha.le (s-1))
    (exteriorRectangle (show a+1 ≤ d from ha) s)
    (exteriorRectangle (show a-1 ≤ d by omega) s) u
  rw [extended_realRow, extended_realRow, extended_realRow, extended_realRow] at h
  exact h

end Kpz.Profile.Cut
