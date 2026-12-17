import Kpz.Yangian.DiagramTable
import Kpz.ThermalCurrent.VertexRayF4

/-!
# Positive roots in type F4

The integer Gram matrix is the one used for the physical square.
Each row of the reflection table is the permutation of the positive
roots other than the corresponding simple root, which is fixed in
this table. The depth decreases on the chosen route to a simple root.
-/

noncomputable section

namespace Kpz.Yangian.SimpleRoots.TypeF4

open Kpz.ThermalCurrent.ShortRoot.F4Table

def index : Fin 4 → Fin 24 := ![7,9,3,16]

private def depth : Fin 24 → ℕ := ![7,2,1,0,2,3,4,0,1,0,7,6,5,3,2,1,0,1,2,3,3,4,5,6]

private def move : Fin 4 → Fin 24 → Fin 24 :=
  ![![0,2,1,3,5,4,6,7,9,8,11,10,12,13,15,14,16,17,20,21,18,19,22,23],
    ![0,1,3,2,4,6,5,8,7,9,10,12,11,14,13,15,16,18,17,19,20,22,21,23],
    ![0,1,2,3,4,5,12,7,14,15,10,11,6,13,8,9,17,16,19,18,21,20,23,22],
    ![23,20,18,17,15,14,13,7,8,9,10,11,12,6,5,4,16,3,2,19,1,21,22,0]]

private def back : Fin 24 → Fin 4 := ![3,0,1,0,3,0,1,0,0,0,0,1,2,1,0,2,0,2,1,2,0,0,1,2]

private def coeff (a : Fin 4) (i : Fin 24) : ℤ :=
  (2 * gram i (index a)) / gram (index a) (index a)

private theorem generate (i : Fin 24) :
    (∃ a, i = index a) ∨
      depth (move (back i) i) < depth i ∧ move (back i) i ≠ index (back i) ∧
      Reflects gram (index (back i)) (move (back i) i) i (coeff (back i) (move (back i) i)) := by
  unfold Reflects
  fin_cases i <;> decide

private theorem step (i : Fin 24) (a : Fin 4) :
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

end Kpz.Yangian.SimpleRoots.TypeF4

