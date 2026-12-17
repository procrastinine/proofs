import Kpz.ThermalCells.RegisterMaps
import Kpz.ThermalCells.ProbeEndpoint

/-!
# Scattering in two disjoint cells

The same map embeds a block of the spin chain and a block with
registers attached. Operators using distinct cells and distinct
registers then commute, including all their derivatives.
-/

noncomputable section

open Fin.NatCast
open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.Cells

open Periodic

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable {N d L m n r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V)

lemma placed_comm {p q : Fin L} (h : p ≠ q) (X Y : ChainOp d m) :
    Commute (placeCell d m p X) (placeCell d m q Y) := by
  apply Commute.of_map (cellMap d m L).injective
  rw [placeCell_apply,placeCell_apply]
  exact loc_comm h _ _

def inCell (p : Fin L) : PairM α (Cfg d m) →ₐ[ℂ] PairM α (Cfg d (m*L)) :=
  extend α (placeCell d m p)

lemma inCell_star (p : Fin L) (X : PairM α (Cfg d m)) :
    inCell p Xᴴ = (inCell p X)ᴴ := extend_star _ (placeCell_star p) X

lemma disjoint_cells {p q : Fin L} (h : p ≠ q)
    (X : PairM α (Cfg d m)) (Y : PairM β (Cfg d m)) :
    Commute (eA2 β (inCell p X)) (eB2 α (inCell q Y)) := by
  rw [kron_decomp X,kron_decomp Y]
  simp only [inCell,map_sum,map_smul,extend_aux,extend_site,map_mul,eA2_aux,eB2_aux,
    eA2_site,eB2_site]
  refine Commute.sum_left _ _ _ fun _ _ => Commute.sum_left _ _ _ fun _ _ =>
    Commute.sum_left _ _ _ fun _ _ => Commute.sum_left _ _ _ fun _ _ => ?_
  refine Commute.sum_right _ _ _ fun _ _ => Commute.sum_right _ _ _ fun _ _ =>
    Commute.sum_right _ _ _ fun _ _ => Commute.sum_right _ _ _ fun _ _ => ?_
  apply Commute.smul_left
  apply Commute.smul_right
  apply Commute.mul_left
  · apply Commute.mul_right
    · apply Commute.map
      exact aux_site_comm _ _
    · exact aux_site_comm _ _
  · apply Commute.mul_right
    · exact (aux_site_comm _ _).symm
    · exact (placed_comm h _ _).map _

variable [NeZero m] [NeZero L]

def base (m : ℕ) [NeZero m] (p : Fin L) := ((m*p.val:ℕ) : Fin (m*L))

lemma base_zero : base m (0 : Fin L) = 0 := by simp [base]
lemma base_one : base m (1 : Fin 2) = (m:Fin (m*2)) := by simp [base]

lemma block_sites (p : Fin L) :
    segment (base m p) m = (lI m).map (fun a => index m L (p,a)) := by
  rw [Periodic.segment,lI,List.map_reverse,List.finRange,List.map_ofFn]
  simp only [index_nat,base,Nat.cast_add,add_comm]
  rfl

lemma inCell_row (p : Fin L) (U : PairM α (Fin d)) :
    inCell p (monodromy (fun _ => U) (lI m)) =
    monodromy (fun _ => U) (segment (base m p) m) := by
  rw [block_sites,monodromy,monodromy,map_list_prod,List.map_map,List.map_map]
  apply congrArg List.prod
  refine List.map_congr_left fun i _ => ?_
  exact extend_at _ _ _ (placeCell_loc p i) U

lemma inCell_walk (p : Fin L) (z : ℝ) :
    inCell p (walk Q (0 : Fin m) m z) = walk Q (base m p) m z := by
  rw [walk,segment_full,inCell_row]
  rfl

end Kpz.Yangian.Cells
