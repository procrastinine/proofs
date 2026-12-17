import Kpz.ThermalCells.EndpointBound
import Kpz.ThermalCells.CellRotations
import Kpz.YangianEnergy.Invariance

/-!
# Rotation symmetry of the end corrections

First commute the generator of all three spins through the moving
probe. Taking a derivative preserves commutation. At the retained
orders the probe is an identity factor, so its generator drops out.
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

open Kpz.ThermalHierarchy Kpz.ThermalCurrent

variable {X : Mat α} {p : One d} [NeZero d] [NeZero m]

omit [NeZero d] [NeZero m] in
lemma Intertwines.source_comm (h : Intertwines Q R K)
    {B : PairM α (Fin d)} (hK : ∀ z, Commute (K z) B) (z : ℝ) :
    Commute (source K z) B := by
  have hd := commute_iterated h.smooth (fun z => (hK z).symm) 1 z
  rw [iteratedDeriv_one] at hd
  have hk := Probe.commute_adjoint (hK z).symm (mul_eq_one_comm.mp (h.unitary z))
  exact (hk.mul_right hd).neg_right.symm

omit [NeZero m] [NeZero d] in
lemma rotate_walk [NeZero L] (hp : ∀ z, Commute (total p) (Q.R z))
    (i : Fin L) (n : ℕ) (z : ℝ) :
    Commute (jointCharge p) (walk Q i n z) := by
  induction n with
  | zero => rw [walk_zero]; exact Commute.one_right _
  | succ n ih => rw [walk_last]; exact (Q.placed_invariant hp _ _).mul_right ih

def allSpins (X : Mat α) (p : One d) (m : ℕ) :=
  auxHom (α × Fin d) (Cfg d m) (auxHom α _ X + siteHom α _ p) + siteHom _ _ (charge p)

omit [NeZero d] [NeZero m] in
lemma spins_left :
    allSpins X p m =
    eA2 (Fin d) (auxHom α _ X + siteHom α _ (charge (L := m) p)) +
      auxHom (α × Fin d) (Cfg d m) (siteHom α _ p) := by
  rw [allSpins,map_add,map_add,eA2_aux,eA2_site,add_right_comm]

omit [NeZero d] [NeZero m] in
lemma spins_right :
    allSpins X p m = auxHom (α × Fin d) (Cfg d m) (auxHom α _ X) +
      eB2 α (jointCharge (L := m) p) := by
  rw [allSpins,jointCharge,map_add,map_add,eB2_aux,eB2_site,add_assoc]

lemma Intertwines.moved_comm (h : Intertwines Q R K)
    (hp : ∀ z, Commute (total p) (Q.R z))
    (hK : ∀ z, Commute (K z) (auxHom α _ X + siteHom α _ p)) (z : ℝ) :
    Commute (allSpins X p m) (Probe.moved Q (0 : Fin m) m (source K) z) := by
  let W := walk Q (0 : Fin m) m z
  have hw : Commute (allSpins X p m) (eB2 α W) := by
    rw [spins_right]
    exact (commute_eB2 W X).symm.add_left ((rotate_walk hp _ _ _).map (eB2 α))
  have hu : eB2 α W * (eB2 α W)ᴴ = 1 := by
    rw [← eB2_conjTranspose,← map_mul,walk_unit,map_one]
  have hs : Commute (allSpins X p m) (auxHom _ _ (source K z)) :=
    ((h.source_comm hK z).symm.map (auxHom _ _)).add_left (aux_site_comm _ _).symm
  exact (hw.mul_right hs).mul_right (Probe.commute_adjoint hw hu)

lemma Intertwines.cellEnd_comm (h : Intertwines Q R K)
    (hp : ∀ z, Commute (total p) (Q.R z))
    (hK : ∀ z, Commute (K z) (auxHom α _ X + siteHom α _ p)) (hn : n ≤ m-1) :
    Commute (cellEnd Q K m n) (auxHom α _ X + siteHom α _ (charge p)) := by
  have hs := smooth_source h.smooth
  have he := (commute_iterated (Probe.smooth_moved Q hs (0:Fin m) m)
    (h.moved_comm hp hK) n 0).symm
  have hjet : iteratedDeriv n (Probe.moved Q (0:Fin m) m (source K)) 0 =
      eA2 (Fin d) (cellEnd Q K m n) :=
    (Probe.same_endpoint Q hs n hn).trans (jet_map _ (Probe.smooth_endpoint Q hs) n)
  rw [hjet,spins_left] at he
  have hz := he.sub_right (commute_eA2 (cellEnd Q K m n) p)
  rw [add_sub_cancel_right] at hz
  exact Commute.of_map (Probe.first_injective (β := Fin d)) hz

theorem Intertwines.endpoint_rotates {c : Flows} (h : Intertwines Q R K)
    (hc : width c ≤ m)
    (hp : ∀ z, Commute (total p) (Q.R z))
    (hR : Commute R.R (auxHom α _ X + siteHom α _ p))
    (hK : ∀ z, Commute (K z) (auxHom α _ X + siteHom α _ p)) :
    Commute (endpointTangent Q R K m c)
      (auxHom α _ X + siteHom α _ (cellSpin p m)) := by
  have he : Commute (endCorrection Q K m c) (auxHom α _ X + siteHom α _ (charge p)) := by
    refine Commute.sum_left _ _ _ fun i hi => ?_
    have he := width_le.mp hc i hi
    exact ((h.cellEnd_comm hp hK (by omega : i ≤ m-1)).smul_left _).smul_left _
  have hf := he.map (Cells.extend α (encode d m).toAlgHom)
  rw [map_add,extend_aux,extend_site] at hf
  exact ((Kpz.ThermalTransport.rotate_group hR m).mul_left hf).smul_left _

end Displacement
end Kpz.Yangian.Cells
