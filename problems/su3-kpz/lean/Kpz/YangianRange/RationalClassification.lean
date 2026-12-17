import Kpz.YangianRange.CrossingLocal
import Kpz.YangianRange.RowInterior
import Kpz.YangianRange.Classification

/-!
# The bulk Yangian test on a site with a rational square

For a Lie invariant density, one nonzero direction of the bare
ordered pair tests membership in the finite local hierarchy.
The criterion uses the mean square in the bulk. Passing forces
an exact difference of two local charges at the ends, with the
same conclusion in every Lie direction.
-/

noncomputable section

open Matrix Filter Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows
open Kpz.ThermalState Kpz.ThermalHierarchy Kpz.Setting

namespace Kpz.Yangian.Range

open Periodic Block

variable {N d m : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    {A : Obs d (m+1)} {v y : Fin N → ℝ} {F : ∀ L, Obs d L}

namespace Density

variable (Q : RationalSquare V)

theorem commutant_of_test (hv : V.act v ≠ 0) (ha : Represents V A F)
    (hy : y ≠ 0) (ht : PairTest V F y) :
    InteriorCommutes F (interval (toCfg Q.h8)) :=
  (Row.local_variation Q hv ha hy ht).interior ha.ends

theorem pair_iff (hv : V.act v ≠ 0) (ha : Represents V A F)
    (hh : Aᴴ = A) (ht : ntr A = 0) (hy : y ≠ 0) :
    PairTest V F y ↔
    ∃! c : Flows, width c ≤ m+1 ∧
      Ends (fun L => F L - combination (Density Q) L c) := by
  rw [← commutant Q hv ha hh ht]
  exact ⟨commutant_of_test Q hv ha hy,fun h => test_of_commutant Q hv ha hh ht h y⟩

theorem ends_iff (hv : V.act v ≠ 0) (ha : Represents V A F)
    (hh : Aᴴ = A) (ht : ntr A = 0) (hy : y ≠ 0) :
    Ends (fun L => adM (F L) (ordered V (V.act y) L)) ↔
    ∃! c : Flows, width c ≤ m+1 ∧
      Ends (fun L => F L - combination (Density Q) L c) :=
  (ha.test_ends y).symm.trans (pair_iff Q hv ha hh ht hy)

end Density
end Kpz.Yangian.Range
