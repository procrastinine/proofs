import Kpz.ThermalCells.Bond
import Kpz.YangianEnergy.FlowRing

/-!
# One simultaneous change of basis for the whole hierarchy

In a cell long enough for the energy and its boost successor, both
charges and the total physical spin become translation-invariant
nearest-neighbour sums. This holds for every finite real linear
combination of logarithmic derivatives.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast
open scoped Kronecker Matrix.Norms.Operator ContDiff

namespace Kpz.Yangian

open Kpz.ThermalState Kpz.ThermalHierarchy Periodic

namespace Cells

variable {d m L M N : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

def spinTerm (q : One d) (hq : qᴴ = q) (m : ℕ) [NeZero m] : LocalTerm d m where
  op _ _ i := loc i q
  herm _ _ _ i := by rw [conjTranspose_loc,hq]
  natural _ _ _ _ _ _ h := by simpa using h 0 (NeZero.pos m) q

end Cells

namespace RationalSquare

open Cells

variable {d m L N : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {c : Flows}

def localTerm (hc : width c ≤ m) : LocalTerm d m where
  op _ _ i := Q.flowDensity i c
  herm _ _ _ i := Q.flowDensity_herm c i
  natural f g i j hL hM h := by
    change f (∑ n ∈ c.support, c n • Q.densityAt n i) =
      g (∑ n ∈ c.support, c n • Q.densityAt n j)
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have he := densityAt_agree Q h ((width_le.mp hc) n hn) hL hM
    rw [← Complex.coe_smul, ← Complex.coe_smul (c n) (Q.densityAt n j),
      map_smul, map_smul, he]

variable [NeZero m] [NeZero L]

theorem flow_grouped (hc : width c ≤ m) (hL : 4 ≤ L) :
    Matrix.reindex (pack d m L) (pack d m L) (Q.flow (m*L) c) =
      hamiltonian hL (Q.localTerm hc).bond := by
  rw [Q.flow_density_sum]
  exact (Q.localTerm hc).grouped hL

/-- The cell interaction is fixed once the width is chosen.
In particular no size-dependent change of the tilting observable is needed. -/
theorem grouped (hc : width c + 1 ≤ m) {q : One d} (hq : qᴴ = q) :
    Q.Grouped m c q := by
  have hm : width c ≤ m := by omega
  have hs := (width_shift c).trans hc
  refine ⟨(Q.localTerm hm).bond,(Q.localTerm hs).bond,(spinTerm q hq m).bond,
    (Q.localTerm hm).bond_herm,(Q.localTerm hs).bond_herm,(spinTerm q hq m).bond_herm,?_⟩
  intro L _ hL
  exact ⟨pack d m L, Q.flow_grouped hm hL,Q.flow_grouped hs hL,(spinTerm q hq m).grouped hL⟩

end RationalSquare
end Kpz.Yangian
