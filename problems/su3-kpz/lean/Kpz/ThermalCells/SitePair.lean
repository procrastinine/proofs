import Kpz.ThermalCells.RingAt
import Kpz.ThermalCells.Physical
import Kpz.YangianEnergy.ProbeRotation

/-!
# Local correlations in a finite-range periodic flow

The two probes are arbitrary matrices on one site. Translation permits
any slot in the first cell to serve as the origin. Lifting each probe
to the first leg of a bond identifies the blocked and unblocked pairs.
-/

noncomputable section
open Matrix Finset Filter Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.Setting Kpz.Singlet Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalHierarchy
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator Kronecker Fin.CommRing

namespace Kpz.Yangian

open Cells Periodic Equilibrium.Offset

variable {N d m n L : ℕ} [NeZero d] [NeZero m] [NeZero L] {G : LieAlg N} {V : Rep G (Fin d)}
    {h : Two d} {hh : hᴴ = h} {β t : ℝ}


namespace Periodic

def sitePair (H : ChainOp d L) (X W : One d) (β t : ℝ) (a b : Fin L) :=
  connected H β (loc a X) (evo H t (loc b W))

omit [NeZero d] [NeZero L] in
lemma connected_evo_change {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (H X W : Matrix ι ι ℂ) (β t : ℝ) :
    connected H β X (evo H t W) =
      connected (reindex e e H) β (reindex e e X) (evo (reindex e e H) t (reindex e e W)) := by
  unfold connected
  rw [← evo_change,← product_change,gibbs_change,gibbs_change,gibbs_change]

omit [NeZero d] in
lemma sitePair_add {H : ChainOp d L} (hH : TranslationInvariant H) (X W : One d)
    (β t : ℝ) (a b i : Fin L) :
    sitePair H X W β t a b = sitePair H X W β t (a+i) (b+i) := by
  have hr : reindex (rotate d i) (rotate d i) H = H := hH i
  unfold sitePair
  rw [connected_evo_change (rotate d i),rotate_loc,rotate_loc,hr]

end Periodic

namespace Cells

def slotProbe (i : Fin m) (X : One d) := inside i X ⊗ₖ (1 : One (d^m))

omit [NeZero m] [NeZero d] in
lemma slotProbe_star (i : Fin m) {X : One d} (hx : Xᴴ = X) :
    (slotProbe i X)ᴴ = slotProbe i X := by
  rw [slotProbe,conjTranspose_kronecker,conjTranspose_one,inside,conjTranspose_reindex,
    conjTranspose_loc,hx]

omit [NeZero m] in
lemma slotProbe_density (i : Fin m) (X : One d) :
    bondDensity (slotProbe i X) = spinDensity (inside i X) := bondMap_left _

omit [NeZero m] [NeZero d] in
lemma slotProbe_link (hL : 4 ≤ L) (i : Fin m) (X : One d) (a : Fin L) :
    link hL (slotProbe i X) a = loc a (inside i X) := by
  rw [link,slotProbe,pair_kron,loc_one,mul_one]

end Cells

namespace RationalSquare

variable (Q : RationalSquare V) {c : Flows}

/-- The physical-site pair, extended by zero at length zero. -/
def siteRing (c : Flows) (X W : One d) (β t : ℝ) (x : ℤ) (L : ℕ) : ℂ :=
  if hL : L ≠ 0 then
    let _ : NeZero L := ⟨hL⟩
    sitePair (Q.flow L c) X W β t 0 (x:Fin L)
  else 0

lemma siteRing_cells (hc : width c ≤ m) (hL : 4 ≤ L) (X W : One d) (β t : ℝ) (x : ℤ)
    (i : Fin m) (hx : 2*(carry i x).natAbs < L) :
    Q.siteRing c X W β t x (m*L) =
      ringAt (Q.localTerm hc).bond (slotProbe i X) (slotProbe (slot i x) W) β t (carry i x) L := by
  have ht := Q.translation_flow (hc.trans (Nat.le_mul_of_pos_right m (NeZero.pos L)))
  have hp (p : Fin L) (j : Fin m) (A : One d) :
      reindex (pack d m L) (pack d m L) (loc (index m L (p,j)) A) = loc p (inside j A) :=
    cellMap_loc p j A
  rw [siteRing,dite_eq_left (NeZero.ne (m*L)),sitePair_add ht X W β t _ _ (index m L (0,i)),
    zero_add,add_comm (x:Fin (m*L)),index_slot i x hx,sitePair,connected_evo_change (pack d m L),
    hp,hp,Q.flow_grouped hc hL,ringAt_eq hL,ringPair,slotProbe_link,slotProbe_link]

end RationalSquare
end Kpz.Yangian
