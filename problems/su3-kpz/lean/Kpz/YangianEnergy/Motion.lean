import Kpz.YangianEnergy.LogFlux

/-!
# The boost recurrence for the full hierarchy

On a ring of L sites the first L-2 consecutive pairs of charges
obey the flux recurrence exactly. The sign is fixed by the convention
that the first charge is the Hamiltonian.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast
open scoped Matrix.Norms.Operator ContDiff

namespace Kpz.Yangian

namespace RationalSquare

open Periodic

variable {N d L : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} (Q : RationalSquare V)

variable [NeZero L]

/-- A density for the action of a charge on the nearest-neighbour bonds. -/
def motion (n : ℕ) (i : Fin L) : ChainOp d L :=
  -(iteratedDeriv n (logFlux (Q.density i (n+1)) (Q.generator L (n+1))) 0)

theorem motion_sum (n : ℕ) :
    Q.chargeAt L (n+1) = -Complex.I • (∑ i : Fin L, Q.motion n i) := by
  let F := fun i : Fin L => logFlux (Q.density i (n+1)) (Q.generator L (n+1))
  have he : (fun t => ∑ i, F i t) = deriv (Q.generator L (n+1)) :=
    logFlux_sum (fun i => Q.density i (n+1)) (fun i => Q.smooth_density i (n+1))
  have hf (i : Fin L) : Smooth (F i) :=
    smooth_logFlux (Q.smooth_density i (n+1)) (Q.smooth_generator (n+1))
  rw [Q.chargeAt_eq, iteratedDeriv_succ']
  erw [← he, iteratedDeriv_fun_sum (f := F)
    (fun i _ => smooth_at (hf i) n _)]
  unfold motion
  rw [Finset.sum_neg_distrib, neg_smul, smul_neg, neg_neg]

variable [NeZero d]

lemma same_generator {n m : ℕ} (hn : n ≤ m) (hm : m+2 ≤ L) :
    Same n (Q.generator L n) (Q.generator L m) := by
  refine Same.cancel_right (p := Q.transfer L) ?_ (Q.smooth_generator n)
    (Q.smooth_generator m) (Q.smooth_transfer L) Q.transfer_unit
  exact (Q.local_log (show n+2 ≤ L by omega)).symm.trans ((Q.local_log hm).mono hn)

theorem motion_identity (hL : 4 ≤ L) {n : ℕ} (hn : n+3 ≤ L) (i : Fin L) :
    adM (link hL Q.h8 i) (Q.chargeAt L n) = Q.motion n i - Q.motion n (i+1) := by
  let D := (Complex.I • adM (link hL Q.h8 i)).restrictScalars ℝ
  have hd (X Y : ChainOp d L) : D (X * Y) = D X * Y + X * D Y := by
    simp only [D, LinearMap.restrictScalars_apply, LinearMap.smul_apply,
      ad_mul, smul_add, smul_mul_assoc, mul_smul_comm]
  let R := fun t => Q.density (i+1) (n+1) t - Q.density i (n+1) t
  have hR : Smooth R := (Q.smooth_density _ _).sub (Q.smooth_density _ _)
  have h : Same (n+1) (fun u => D (Q.transfer L u)) (fun u => R u * Q.transfer L u) := by
    have he := (Q.local_insertion (i+1) (show n+1+2 ≤ L by omega)).sub
      (Q.local_insertion i hn) (Q.smooth_term _) ((Q.smooth_density _ _).mul (Q.smooth_transfer L))
      (Q.smooth_term _) ((Q.smooth_density _ _).mul (Q.smooth_transfer L))
    exact (Same.of_eq (Q.transfer_flux hL i)).trans
      (he.trans (Same.of_eq fun t => (sub_mul _ _ _).symm))
  have he := logFlux_same D hd (Q.smooth_transfer L) (Q.smooth_generator (n+1))
    hR Q.transfer_unit ((Q.local_log hn).mono (show n ≤ n+1 by omega)) h
  have he' := he n le_rfl
  let G' := Q.generator L (n+1)
  have hG' : Smooth G' := Q.smooth_generator _
  have hR' : logFlux R G' = fun t =>
      logFlux (Q.density (i+1) (n+1)) G' t - logFlux (Q.density i (n+1)) G' t :=
    funext fun u => logFlux_sub (Q.smooth_density _ _) (Q.smooth_density _ _) _ u
  rw [iterated_linear D (Q.smooth_generator _), hR',
    iteratedDeriv_fun_sub (smooth_at (smooth_logFlux (Q.smooth_density _ _) hG') _ _)
      (smooth_at (smooth_logFlux (Q.smooth_density _ _) hG') _ _)] at he'
  rw [Q.chargeAt_eq, (Q.same_generator (show n ≤ n+1 by omega) hn) n le_rfl,
    map_smul, motion, motion, neg_sub_neg]
  exact he'

end RationalSquare

end Kpz.Yangian
