import Kpz.YangianEnergy.Hierarchy
import Kpz.Yangian.Symmetry

/-!
# The first member is the Hamiltonian

Swapping the auxiliary space with the next site converts the velocity
of the physical scattering matrix into the interaction on that bond.
The sign here fixes the normalization of the higher charges.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast
open scoped Matrix.Norms.Operator ContDiff

namespace Kpz.Yangian

open scoped Kronecker

namespace Periodic

variable {d L : ℕ} {i j : Fin L}

lemma thA_tensor (i : Fin L) (A B : One d) :
    thA i (A ⊗ₖ B) = auxHom (Fin d) (Cfg d L) A * siteHom (Fin d) (Cfg d L) (loc i B) := by
  rw [← thA_aux i, ← thA_site, ← map_mul, auxHom_apply, siteHom_apply,
    ← mul_kronecker_mul, mul_one, one_mul]

lemma exchangeAt_tensor (hij : i ≠ j) (A B : One d) :
    exchangeAt j * thA i (B ⊗ₖ A) * exchangeAt j =
      siteHom (Fin d) (Cfg d L) (loc i A * loc j B) := by
  have hc : Commute (siteHom (Fin d) (Cfg d L) (loc i A)) (exchangeAt j) :=
    commute_siteHom_thA (fun a b => loc_comm hij A _) _
  rw [thA_tensor, ← mul_assoc, exchangeAt_move, mul_assoc, hc.eq,
    mul_assoc, ← mul_assoc (exchangeAt j), exchangeAt_square, one_mul, ← map_mul, loc_comm hij]

lemma exchangeAt_flip (hij : i ≠ j) (M : Two d) :
    exchangeAt j * thA i (Kpz.Yangian.flip M) * exchangeAt j =
      siteHom (Fin d) (Cfg d L) (pair hij M) := by
  rw [sum_two M]
  simp only [map_sum, map_smul, flip_kron, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
    smul_mul_assoc, exchangeAt_tensor hij, pair_kron]

end Periodic

namespace RationalSquare

open Periodic

variable {N d L : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} (Q : RationalSquare V)

variable [NeZero d]

lemma core_zero :
    deriv Q.R 0 * (Q.R 0)ᴴ = -Complex.I • Kpz.Yangian.flip Q.h8 := by
  have e := Q.checked_one (AlgHom.id ℂ (Two d))
  rw [iteratedDeriv_one] at e
  erw [Q.checked_deriv, AlgHom.id_apply, AlgHom.id_apply] at e
  rw [Q.regular, swapM_herm, flip_swap, ← smul_mul_assoc, ← mul_smul_comm, ← e,
    ← mul_assoc, swapM_mul_swapM, one_mul]

variable [NeZero L]

theorem densityAt_zero (i : Fin L) (hij : i ≠ i+1) : Q.densityAt 0 i = pair hij Q.h8 := by
  have hl : 0+2 ≤ L := by
    by_contra! hh
    have hL := NeZero.pos L
    have he : L = 1 := by omega
    subst L
    exact hij (Subsingleton.elim _ _)
  apply siteHom_injective (α := Fin d)
  rw [densityAt, iteratedDeriv_zero, map_smul, Q.pure_density i hl, Q.moved_zero,
    Q.core_zero, map_smul, mul_smul_comm, smul_mul_assoc, smul_smul, mul_neg,
    Complex.I_mul_I, neg_neg, one_smul, Nat.zero_add, Nat.cast_one, exchangeAt_flip hij]

theorem chargeAt_zero (hL : 4 ≤ L) : Q.chargeAt L 0 = hamiltonian hL Q.h8 :=
  sum_congr rfl fun i _ => Q.densityAt_zero i (next_ne hL i).symm

theorem chargeAt_conserved (hL : 4 ≤ L) {n : ℕ} (hn : n+2 ≤ L) :
    Commute (hamiltonian hL Q.h8) (Q.chargeAt L n) := by
  rw [← Q.chargeAt_zero hL]
  exact Q.hierarchy_commute (by omega) hn

end RationalSquare

end Kpz.Yangian
