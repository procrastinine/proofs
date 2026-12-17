import Kpz.ModeExclusion.PulseCollection

/-!
# Signed rectangular observables

The same signed labels used for the joint charge spectrum specify the
spin cut of a word. An inactive label acts as the identity.
-/
noncomputable section

open Matrix Finset Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre
open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.LaxFamily
open scoped InnerProductSpace

namespace Kpz.ModeExclusion.Quantum

variable {n d : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d}
  {T U : Hs d →L[ℂ] Hs d} {A B : Fin n → Hs d}

variable {X : Type} (hS : IsDefiningSU S)

def orientedCut (i : RowIndex d × Bool) (v : ℝ) (k : Fin n) :=
  let R := exteriorRectangle (row_height i.1) (i.1.2+1)
  let V := spinCut hS R (row_height i.1) (Nat.succ_pos _) v k
  if i.2 then V else -(star (rectangularRows S hS i.1 v) V)

lemma oriented_spin (i : RowIndex d × Bool) (v : ℝ) :
    SpinRow S (orientedRow (rectangularRows S hS) i v) (orientedCut hS i v) := by
  have h := spin_rectangle hS (exteriorRectangle (row_height i.1) (i.1.2+1))
    (row_height_lt i.1) (Nat.succ_pos _) (Nat.succ_pos _) v
  rcases i with ⟨i,_|_⟩
  · exact h.reverse fun _ => TrowA_mem_H0 _
  · exact h

open Classical in
def selected (i : X → RowIndex d × Bool) (v : X → ℝ) (active : Set X) : Collection X S where
  row x := if x ∈ active then orientedRow (rectangularRows S hS) (i x) (v x) else 1
  cut x := if x ∈ active then orientedCut hS (i x) (v x) else 0
  valid x := by
    split
    · exact oriented_spin hS (i x) (v x)
    · exact SpinRow.identity S

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {a s : ℕ} (R : RectangleModule ι d a s) (ha : a ≤ d) (ha₁ : 1 ≤ a)
    (i : X → RowIndex d × Bool) (v : X → ℝ) (active : Set X)

lemma selected_commute (x : X) :
    Commute (R.realGate S hS ha ha₁ 0).Trow ((selected hS i v active).row x) := by
  have hc := realGate_commute R (exteriorRectangle (row_height (i x).1) ((i x).1.2+1))
    hS ha (row_height (i x).1) ha₁ (Nat.succ_pos _) 0 (v x)
  dsimp only [selected]
  split
  · unfold orientedRow
    split
    · exact hc
    · exact commute_adjoint (rectangular_unitary hS _ _) hc
  · exact Commute.one_right _

end Kpz.ModeExclusion.Quantum
