import Kpz.YangianEnergy.HierarchyBoost
import Kpz.YangianEnergy.Spin

/-!
# Spin invariance of the local hierarchy

The physical and auxiliary spins are conserved by each gate, hence
by the propagated derivative and the final swap. The partial trace
removes the auxiliary spin from this relation. In particular each
density is invariant before summing over its translates.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast
open scoped Matrix.Norms.Operator ContDiff

namespace Kpz.Yangian

namespace Periodic

variable {d L : ℕ}

def jointCharge (q : One d) : register d L :=
  auxHom (Fin d) (Cfg d L) q + siteHom (Fin d) (Cfg d L) (charge q)

theorem joint_commutes {X : Two d} {q : One d} (hc : Commute (total q) X) (i : Fin L) :
    Commute (jointCharge q) (thA i X) := by
  have he : jointCharge (L := L) q =
      thA i (total q) + ∑ j ∈ ({i} : Finset (Fin L))ᶜ,
        siteHom (Fin d) (Cfg d L) (loc j q) := by
    change _ = thA i (auxHom (Fin d) (Fin d) q + siteHom (Fin d) (Fin d) q) + _
    rw [jointCharge, charge, map_sum, ← Finset.sum_add_sum_compl {i}, sum_singleton,
      map_add, thA_aux, thA_site, add_assoc]
  rw [he]
  refine (hc.map (thA i)).add_left (Commute.sum_left _ _ _ fun j hj => ?_)
  have hn : j ≠ i := by simpa using hj
  exact commute_siteHom_thA (fun a b => loc_comm hn q _) X

theorem ptr_charge {M : register d L} {q : One d} (hc : Commute (jointCharge q) M) :
    Commute (charge q) (ptrA M) := by
  have h := congrArg ptrA hc.eq
  rw [jointCharge, add_mul, mul_add, Kpz.Rows.ptrA_add, Kpz.Rows.ptrA_add,
    ptrA_siteHom_mul, ptrA_mul_siteHom, ptrA_aux_mul] at h
  exact add_left_cancel h

end Periodic

namespace RationalSquare

open Periodic

variable {N d L : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} (Q : RationalSquare V)

lemma invariant_R (u : ℝ) : Invariant V (Q.R u) :=
  fun a => ((Q.labels.gate u).total a).eq

lemma placed_invariant {q : One d} (hq : ∀ u, Commute (total q) (Q.R u))
    (i : Fin L) (u : ℝ) : Commute (jointCharge q) (Q.placed i u) :=
  joint_commutes (hq u) i

variable [NeZero L] [NeZero d]

lemma moved_invariant {q : One d} (hq : ∀ u, Commute (total q) (Q.R u))
    (i : Fin L) (n : ℕ) (u : ℝ) : Commute (jointCharge q) (Q.moved i n u) := by
  induction n with
  | zero =>
    rw [Q.moved_zero]
    apply joint_commutes
    have hd := commute_iterated Q.smooth_R hq 1 u
    rw [iteratedDeriv_one] at hd
    exact hd.mul_right (comm_conjTranspose_of_unitary (Q.labels.unitary u).2 (hq u).symm).symm
  | succ n ih =>
    rw [Q.moved_succ]
    exact ((Q.placed_invariant hq _ _).mul_right ih).mul_right
      (comm_conjTranspose_of_unitary (Q.placed_unitary _ _).2
        (Q.placed_invariant hq _ _).symm).symm

lemma density_invariant {q : One d} (hq : ∀ u, Commute (total q) (Q.R u))
    (i : Fin L) (n : ℕ) (u : ℝ) : Commute (charge q) (Q.density i n u) := by
  have hs (j : Fin L) : Commute (jointCharge q) (exchangeAt j) := by
    rw [← Q.placed_zero]
    exact Q.placed_invariant hq j _
  exact ptr_charge (((hs _).mul_right (Q.moved_invariant hq i n u)).mul_right (hs _))

theorem densityAt_charge {q : One d} (hq : ∀ u, Commute (total q) (Q.R u))
    (n : ℕ) (i : Fin L) : Commute (Q.densityAt n i) (charge q) :=
  ((commute_iterated (Q.smooth_density i n) (Q.density_invariant hq i n) n 0).smul_right _).symm

theorem densityAt_spin (n : ℕ) (i : Fin L) (a : Fin N) :
    Commute (Q.densityAt n i) (charge (V.T a)) :=
  Q.densityAt_charge (fun u => ((Q.labels.gate u).total a).symm) n i

theorem densityAt_direction (n : ℕ) (i : Fin L) (v : Fin N → ℝ) :
    Commute (Q.densityAt n i) (charge (V.act v)) :=
  Q.densityAt_charge (fun u => (show Commute (Q.R u) (total (V.act v)) from
    (Q.invariant_R u).act v).symm) n i

theorem chargeAt_direction (n : ℕ) (v : Fin N → ℝ) :
    Commute (Q.chargeAt L n) (charge (V.act v)) :=
  Commute.sum_left _ _ _ fun i _ => Q.densityAt_direction n i v

end RationalSquare

end Kpz.Yangian
