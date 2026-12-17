import Kpz.Yangian.DiagramTable
import Kpz.ThermalCurrent.VertexRayG2

/-!
# Positive roots in type G2

The integer Gram matrix is the one used for the physical square.
Each row of the reflection table is the permutation of the positive
roots other than the corresponding simple root, which is fixed in
this table. The depth decreases on the chosen route to a simple root.
-/

noncomputable section

namespace Kpz.Yangian.SimpleRoots.TypeG2

open Kpz.ThermalCurrent.ShortRoot.G2Table

def index : Fin 2 → Fin 6 := ![0,1]

private def depth : Fin 6 → ℕ := ![0,0,1,2,1,2]

private def move : Fin 2 → Fin 6 → Fin 6 :=
  ![![0,4,3,2,1,5],
    ![2,1,0,3,5,4]]

private def back : Fin 6 → Fin 2 := ![0,0,1,0,0,1]

private def coeff (a : Fin 2) (i : Fin 6) : ℤ :=
  (2 * gram i (index a)) / gram (index a) (index a)

private theorem generate (i : Fin 6) :
    (∃ a, i = index a) ∨
      depth (move (back i) i) < depth i ∧ move (back i) i ≠ index (back i) ∧
      Reflects gram (index (back i)) (move (back i) i) i (coeff (back i) (move (back i) i)) := by
  unfold Reflects
  fin_cases i <;> decide

private theorem step (i : Fin 6) (a : Fin 2) :
    i ≠ index a → Reflects gram (index a) i (move a i) (coeff a i) := by
  unfold Reflects
  fin_cases i <;> fin_cases a <;> decide

theorem table : Table gram index where
  symm i j := by unfold gram; ring
  distinguish := by decide
  generates := by
    refine ⟨depth,fun i => ?_⟩
    rcases generate i with h|h
    · exact Or.inl h
    exact Or.inr ⟨_,_,_,h⟩
  closed i a h := ⟨_,_,step i a h⟩

end Kpz.Yangian.SimpleRoots.TypeG2

