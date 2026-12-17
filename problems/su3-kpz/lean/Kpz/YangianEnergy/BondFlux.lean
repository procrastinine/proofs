import Kpz.YangianEnergy.Hamiltonian
import Kpz.Yangian.ThreeSites

/-!
# Transporting a bond through the periodic row

The local Sutherland identity expresses the commutator of a physical
bond with the transfer matrix as the difference of the insertions
at its endpoints. A cyclic change of the starting site puts that bond
at the right end of the row.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast
open scoped Matrix.Norms.Operator ContDiff

namespace Kpz.Yangian

open scoped Kronecker

namespace Periodic

variable {d L : ℕ} {i j : Fin L}

def extend (hij : i ≠ j) :
    TripleM (Fin d) (Fin d) (Fin d) →ₐ[ℂ] register d L :=
  (Algebra.TensorProduct.lift (auxHom (Fin d) (Cfg d L))
    ((siteHom (Fin d) (Cfg d L)).comp (pair hij)) (fun A H => aux_site_comm A (pair hij H))).comp
    (Matrix.kroneckerAlgEquiv (Fin d) (Fin d × Fin d) ℂ).symm.toAlgHom

lemma extend_kron (hij : i ≠ j) (A : One d) (H : Two d) :
    extend hij (A ⊗ₖ H) = auxHom (Fin d) (Cfg d L) A * siteHom (Fin d) (Cfg d L) (pair hij H) := by
  simp only [extend, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, kroneckerAlgEquiv_symm_apply,
    kroneckerLinearEquiv_symm_kronecker]
  erw [Algebra.TensorProduct.lift_tmul]
  rfl

lemma extend_23 (hij : i ≠ j) (H : Two d) :
    extend hij (emb23 H) = siteHom (Fin d) (Cfg d L) (pair hij H) := by
  rw [emb_bond, extend_kron, map_one, one_mul]

lemma extend_12 (hij : i ≠ j) (H : Two d) :
    extend hij (emb12 H) = thA i H := by
  rw [sum_two H, ← emb12Hom_apply]
  simp only [map_sum, map_smul, emb12Hom_apply, emb_left_kron, extend_kron, pair_kron,
    loc_one, mul_one, thA_tensor]

lemma extend_13 (hij : i ≠ j) (H : Two d) :
    extend hij (emb13 H) = thA j H := by
  rw [sum_two H, ← emb13Hom_apply]
  simp only [map_sum, map_smul, emb13Hom_apply, emb_right_kron, extend_kron, pair_kron,
    loc_one, one_mul, thA_tensor]

lemma ptr_ad (X : ChainOp d L) (M : register d L) :
    ptrA (adM (siteHom (Fin d) (Cfg d L) X) M) = adM X (ptrA M) := by
  rw [ad_apply, ptrA_sub', ptrA_siteHom_mul, ptrA_mul_siteHom, ad_apply]

variable [NeZero L]

lemma segment_two (i : Fin L) (hL : 2 ≤ L) :
    segment i L = segment (i+1+1) (L-2) ++ [i+1, i] := by
  have e := segment_start i ((L-2)+1)
  rw [show L-2+1+1 = L by omega, segment_start, List.append_assoc] at e
  exact e

lemma segment_two_fresh (i : Fin L) (hL : 2 ≤ L) :
    i ∉ segment (i+1+1) (L-2) ∧ i+1 ∉ segment (i+1+1) (L-2) := by
  have h := segment_nodup i (le_refl L)
  rw [segment_two i hL, List.nodup_append] at h
  exact ⟨fun hi => h.2.2 i hi i (by simp) rfl,
    fun hi => h.2.2 _ hi (i+1) (by simp) rfl⟩

end Periodic

namespace RationalSquare

open Periodic

variable {N d L : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} (Q : RationalSquare V)

variable [NeZero d]

lemma placed_flux {i j : Fin L} (hij : i ≠ j) (u : ℝ) :
    Complex.I • adM (siteHom (Fin d) (Cfg d L) (pair hij Q.h8)) (Q.placed j u * Q.placed i u) =
      thA j (deriv Q.R u) * Q.placed i u - Q.placed j u * thA i (deriv Q.R u) := by
  have he : Complex.I • adM (emb23 Q.h8) (emb13 (Q.R u) * emb12 (Q.R u)) =
      emb13 (deriv Q.R u) * emb12 (Q.R u) - emb13 (Q.R u) * emb12 (deriv Q.R u) :=
    physical_sutherland Q.labels Q.symmetric Q.labels u
  have e := congrArg (extend (d := d) hij) he
  simp only [ad_apply, map_smul, map_mul, map_sub, extend_23, extend_13, extend_12] at e
  exact e

lemma bare_flux {i j : Fin L} (hij : i ≠ j) (u : ℝ) (M : register d L)
    (hc : Commute (siteHom (Fin d) (Cfg d L) (pair hij Q.h8)) M) :
    Complex.I • adM (pair hij Q.h8) (ptrA (M * (Q.placed j u * Q.placed i u))) =
      ptrA (M * (thA j (deriv Q.R u) * Q.placed i u)) -
      ptrA (M * (Q.placed j u * thA i (deriv Q.R u))) := by
  rw [← ptr_ad, ← ptrA_sub', ← mul_sub, ← Q.placed_flux hij, mul_smul_comm, Kpz.Rows.ptrA_smul,
    ad_apply, ad_apply, ← mul_assoc, hc.eq, mul_assoc, mul_sub, mul_assoc _ _ (siteHom _ _ _)]

variable [NeZero L]

theorem transfer_flux (hL : 4 ≤ L) (i : Fin L) (u : ℝ) :
    Complex.I • adM (link hL Q.h8 i) (Q.transfer L u) = Q.term (i+1) u - Q.term i u := by
  have h₂ : 2 ≤ L := by omega
  obtain ⟨hi, hj⟩ := segment_two_fresh i h₂
  have hij := (next_ne hL i).symm
  let l := segment (i+1+1) (L-2)
  let M := monodromy (fun _ => Q.R u) l
  have hc : Commute (siteHom (Fin d) (Cfg d L) (pair hij Q.h8)) M :=
    monodromy_commute _ fun k hk A => (loc_pair hij
      (by rintro rfl; exact hi hk) (by rintro rfl; exact hj hk) A _).symm
  have he := Q.bare_flux hij u M hc
  rw [transfer, term, term, ← trace_segment _ i, ← trace_segment
    (Function.update (fun _ => Q.R u) (i+1) (deriv Q.R u)) i, ← trace_segment
    (Function.update (fun _ => Q.R u) i (deriv Q.R u)) i, segment_two i h₂,
    monodromy_append, monodromy_append, monodromy_append, monodromy_update _ _ hi,
    monodromy_update _ _ hj]
  simp only [monodromy_cons, Function.update_self, Function.update_of_ne hij,
    Function.update_of_ne hij.symm]
  simp only [monodromy, List.map_nil, List.prod_nil, mul_one]
  exact he

end RationalSquare

end Kpz.Yangian
