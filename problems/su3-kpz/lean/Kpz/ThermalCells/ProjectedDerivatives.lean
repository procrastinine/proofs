import Kpz.ThermalCells.CellInterchange
import Kpz.ThermalCells.JetConjugation
import Kpz.ThermalCells.CellDerivative

/-!
# Bulk and boundary terms in the same physical space

The two-cell derivative and both copies of the one-cell endpoint
can now be compared in the presence of both registers. Their Taylor
coefficients have the same order cut-off.
-/

noncomputable section

open Fin.NatCast
open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.Cells

open Periodic

namespace Displacement

variable {α : Type} [Fintype α] [DecidableEq α]
variable {N d L m n r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {Q : RationalSquare V}

    {R : Gate α d} {K : ℝ → PairM α (Fin d)}

variable [NeZero m]

def bulk (α : Type) [Fintype α] [DecidableEq α] (Q : RationalSquare V)
    (m n : ℕ) [NeZero m] (z : ℝ) : Mat (System α d m 2) :=
  siteHom _ _ (bulkTerms Q m n z)

def boundary (Q : RationalSquare V) (K : ℝ → PairM α (Fin d))
    (m : ℕ) [NeZero m] (p : Fin L) (z : ℝ) : Mat (System α d m L) :=
  eA2 (Fin d) (inCell p (Probe.endpoint Q m (source K) z))

lemma smooth_boundary (h : Intertwines Q R K) (p : Fin L) :
    Smooth (boundary Q K m p) :=
  smooth_linear ((eA2 (Fin d)).toLinearMap.restrictScalars ℝ)
    (smooth_linear ((inCell p).toLinearMap.restrictScalars ℝ)
      (Probe.smooth_endpoint Q (smooth_source h.smooth)))

lemma smooth_bulk : Smooth (bulk α Q m n) :=
  smooth_linear ((siteHom _ _).toLinearMap.restrictScalars ℝ) (smooth_bulkTerms Q)

lemma move_bulk (z : ℝ) :
    Ad (probe α Q m (1 : Fin 2) z) (velocity (probe α Q m (0 : Fin 2)) z) =
      eB2 α (insertion Q m z) := by
  have he (p : Fin 2) : probe α Q m p =
      fun t => eB2 α (walk Q (base m p) m t) := by
    funext t
    rw [probe,inCell_walk]
  rw [he,he,base_one,base_zero,
    velocity_map (eB2 α) (fun _ => eB2_conjTranspose _) (walk_smooth Q _ _) z,
    Ad,insertion,Ad,map_mul,map_mul,eB2_conjTranspose]

lemma move_boundary (h : Intertwines Q R K) (p : Fin L) (z : ℝ) :
    Ad (probe α Q m p z) (source (auxiliary K m L) z) =
      inCell p (Probe.moved Q (0 : Fin m) m (source K) z) := by
  unfold auxiliary
  rw [source_map (auxHom _ _) (fun _ => (conjTranspose_auxHom _).symm) h.smooth z,
    Probe.moved,Ad,Ad,map_mul,map_mul,inCell_star]
  simp only [inCell,extend_second,extend_aux]
  rfl

variable [NeZero d]

theorem physical_bulk (hn : n+2 ≤ m) :
    Same n (fun z => Ad (probe α Q m (1 : Fin 2) z)
      (velocity (probe α Q m (0 : Fin 2)) z)) (bulk α Q m n) := by
  have hg := smooth_linear ((siteHom (Fin d) _).toLinearMap.restrictScalars ℝ)
    (smooth_bulkTerms (m := m) (n := n) Q)
  have h := (same_insertion Q hn).linear (smooth_insertion Q) hg
    ((eB2 α).toLinearMap.restrictScalars ℝ)
  refine Same.trans (Same.of_eq (move_bulk (Q := Q) (α := α) (m := m)))
    (h.trans (Same.of_eq ?_))
  intro t
  exact eB2_site _

theorem physical_edge (h : Intertwines Q R K) (p : Fin L) (hn : n+2 ≤ m) :
    Same n (fun z => Ad (probe α Q m p z) (source (auxiliary K m L) z))
      (boundary Q K m p) := by
  have ha := smooth_source h.smooth
  have hg := smooth_linear ((eA2 (Fin d)).toLinearMap.restrictScalars ℝ)
    (Probe.smooth_endpoint (m := m) Q ha)
  have hh := ((Probe.same_endpoint (m := m) Q ha).mono (show n ≤ m-1 by omega)).linear
    (Probe.smooth_moved Q ha _ _) hg ((inCell p).toLinearMap.restrictScalars ℝ)
  refine Same.trans (Same.of_eq (move_boundary (m := m) h p)) (hh.trans (Same.of_eq ?_))
  intro t
  exact extend_first _ _

end Displacement
end Kpz.Yangian.Cells
