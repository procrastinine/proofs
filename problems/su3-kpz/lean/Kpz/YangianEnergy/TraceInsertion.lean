import Kpz.YangianEnergy.SquareTrace
import Kpz.LaxFamily.Create

/-!
# Passing a charge covariance through a row of gates

A product of charge-preserving gates has no effect on the trace
covariance. The auxiliary site can therefore be removed even for a
derivative of arbitrarily high order, as soon as the insertion fits
in the ring.
-/


noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast

namespace Kpz.Yangian

open Periodic
open scoped Kronecker Matrix.Norms.Operator


namespace SpinTrace

variable {d L : ℕ} [NeZero d] {q : One d}

lemma add_register (hq : ntr q = 0) (X : ChainOp d L) :
    square (jointCharge q) (siteHom (Fin d) _ X) = square (charge q) X := by
  rw [jointCharge]
  apply embed
  · intro A
    rw [auxHom_apply, siteHom_apply, ntr_pair, mul_one, hq, zero_mul]
  · intro A
    rw [auxHom_apply, siteHom_apply, ← mul_kronecker_mul, ntr_pair, mul_one, mul_one,
      one_mul, ntr_kronecker, ntr_one, mul_one]

lemma omit_site {i : Fin L} {B : ChainOp d L} (hB : (siteMU i).Comm B) (X : Two d) :
    ntr (siteHom (Fin d) _ B * thA i X) = ntr B * ntr X := by
  have h (A C : One d) :
      ntr (siteHom (Fin d) _ B * thA i (A ⊗ₖ C)) = ntr B * ntr (A ⊗ₖ C) := by
    rw [Kpz.LaxFamily.thA_kron, auxHom_apply, siteHom_apply, siteHom_apply, ← mul_kronecker_mul,
      ntr_pair, mul_one, one_mul, one_mul, ntr_at hB, ntr_kronecker, mul_left_comm]
  rw [sum_two X]
  simp only [map_sum, map_smul, Finset.mul_sum, mul_smul_comm, ntr_sum, ntr_smul, h,
    mul_left_comm (ntr B)]

lemma joint (hq : ntr q = 0) (i : Fin L) (X : Two d) :
    square (jointCharge q) (thA i X) = square (total q) X := by
  let B := ∑ j ∈ ({i} : Finset (Fin L))ᶜ, loc j q
  have hb : ntr B = 0 := by
    simp only [B, ntr_sum, ntr_loc, hq, Finset.sum_const_zero]
  have hc : (siteMU i).Comm B := by
    intro a b
    unfold B
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => comm_loc_of_ne (show j ≠ i by simpa using hj) q a b
  have e : jointCharge q = siteHom (Fin d) _ B + thA i (total q) := by
    change _ = _ + thA i (auxHom (Fin d) (Fin d) q + siteHom (Fin d) (Fin d) q)
    rw [jointCharge, charge, ← Finset.sum_add_sum_compl {i}, sum_singleton, map_add,
      map_add, thA_aux, thA_site, ← add_assoc, add_comm]
  rw [e]
  apply embed
  · intro A
    rw [omit_site hc,hb,zero_mul]
  · intro A
    rw [← map_mul, omit_site ((siteMU i).comm_mul hc hc), siteHom_apply,
      ntr_kronecker, ntr_one, one_mul]

end SpinTrace

namespace RationalSquare

open SpinTrace

variable {N d L : ℕ} [NeZero d] [NeZero L] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ)

lemma trace_moved (i : Fin L) (n : ℕ) (u : ℝ) :
    square (jointCharge (V.act v)) (Q.moved i n u) =
      square (total (V.act v)) (deriv Q.R u * (Q.R u)ᴴ) := by
  induction n with
  | zero => rw [moved_zero, joint (V.ntr_act v)]
  | succ n ih =>
    rw [moved_succ, conjugate _ _ _ _ (Q.placed_invariant
      (fun t => (show Commute (Q.R t) (total (V.act v)) from
        (Q.invariant_R t).act v).symm) _ _) (Q.placed_unitary _ _).1]
    exact ih

theorem trace_density (i : Fin L) {n : ℕ} (hn : n+2 ≤ L) (u : ℝ) :
    square (charge (V.act v)) (Q.density i n u) =
      square (total (V.act v)) (deriv Q.R u * (Q.R u)ᴴ) := by
  have hs (j : Fin L) : Commute (jointCharge (V.act v)) (exchangeAt j) := by
    rw [← Q.placed_zero]
    exact Q.placed_invariant (fun t => (show Commute (Q.R t) (total (V.act v)) from
      (Q.invariant_R t).act v).symm) j _
  rw [← add_register (V.ntr_act v), Q.pure_density i hn, conjugate _ _ _ _ (hs _)
    (exchangeAt_square _), Q.trace_moved v]

end RationalSquare
end Kpz.Yangian
