import Kpz.ThermalState.BlockBoundary

/-!
# Complete blocks meeting an observed bond

There are two possibilities. Both observed sites can lie in the same
block, or the bond between them can be a renewal. In either case the
two indices count sites strictly to the left and right of the bond.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState.Block
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
variable {d n : ℕ} [NeZero d]

/-- The left summand means a single block and the right summand
means a renewal between the two observed sites. -/
abbrev Mark := (ℕ × ℕ) ⊕ (ℕ × ℕ)

namespace Mark

def left : Mark → ℕ := Sum.elim Prod.fst Prod.fst
def right : Mark → ℕ := Sum.elim Prod.snd Prod.snd
def width (m : Mark) := left m + right m + 2

theorem bounds (m : Mark) : left m + 2 ≤ width m := by unfold width; omega

variable (η : Bond d) (β : ℝ)

/-- The entire product segment containing both observed sites. -/
def segment : Mark → Segment d
  | .inl (i,j) => interval η β (i+j+1)
  | .inr (i,j) => (interval η β i).join (interval η β j)

theorem length (m : Mark) : (segment η β m).len = width m := by
  rcases m with ⟨i,j⟩|⟨i,j⟩
  · rfl
  · change i+1+(j+1) = i+j+2
    omega

/-- The marked density in a common space indexed by the two margins. -/
def matrix (m : Mark) := (segment η β m).atLength (width m)

theorem matrix_single (i j : ℕ) :
    matrix η β (.inl (i,j)) = state η β (i+j+1) := by
  simp [matrix, segment, Segment.atLength, width, left, right, interval]

theorem nonnegative (m : Mark) : 0 ≤ matrix η β m := by
  have h (P : Segment d) (k : ℕ) (he : P.len = k) : 0 ≤ P.atLength k := by
    subst k; simpa [Segment.atLength] using P.nonneg
  exact h _ _ (length η β m)

theorem normalized (m : Mark) : ntr (matrix η β m) = 1 := by
  have h (P : Segment d) (k : ℕ) (he : P.len = k) : ntr (P.atLength k) = 1 := by
    subst k; simpa [Segment.atLength] using P.normalized
  exact h _ _ (length η β m)

end Mark

namespace Law
variable (L : Law)

/-- Weight before the stationary factor c. -/
def markRaw : Mark → ℝ
  | .inl (i,j) => L.w (i+j+1)
  | .inr (i,j) => L.w i * L.w j

/-- Stationary probability of a given marked interval. -/
def mark (m : Mark) := L.c * L.markRaw m

theorem raw_pos (m : Mark) : 0 < L.markRaw m := by
  rcases m with ⟨i,j⟩|⟨i,j⟩
  · exact L.wpos _
  · exact mul_pos (L.wpos _) (L.wpos _)

theorem mark_pos (m : Mark) : 0 < L.mark m := mul_pos L.cpos (L.raw_pos m)

@[simp] theorem mark_single (i j : ℕ) : L.mark (.inl (i,j)) = L.c * L.w (i+j+1) := rfl
@[simp] theorem mark_crossing (i j : ℕ) :
    L.mark (.inr (i,j)) = L.c * (L.w i * L.w j) := rfl

end Law
end Kpz.ThermalState.Block
