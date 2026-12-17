import Kpz.YangianEnergy.Invariance
import Kpz.Yangian.Support

/-!
# Trace covariance with the square of a charge

An insertion and its normalized trace covariance with a squared
charge are unchanged by adjoining an independent traceless charge.
The statement applies to a single register, a site and an entire
complement equally.
-/


noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast

namespace Kpz.Yangian



open Periodic
open scoped Kronecker

namespace SpinTrace

section Trace

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def square (T : Mat ι) : Mat ι →ₗ[ℂ] ℂ where
  toFun X := ntr (T*T*X) - ntr (T*T) * ntr X
  map_add' X Y := by rw [mul_add, ntr_add, ntr_add, mul_add]; ring
  map_smul' z X := by
    rw [mul_smul_comm, ntr_smul, ntr_smul, RingHom.id_apply, smul_eq_mul]
    ring

lemma square_apply (T X : Mat ι) :
    square T X = ntr (T*T*X) - ntr (T*T) * ntr X := rfl

lemma conjugate (T X U W : Mat ι) (hc : Commute T U) (hu : W*U=1) :
    square T (U*X*W) = square T X := by
  have h : ntr (T*T*(U*X*W)) = ntr (T*T*X) := by
    rw [← mul_assoc, ← mul_assoc, (hc.mul_left hc).eq, mul_assoc U, mul_assoc U,
      ntr_mul_comm U, mul_assoc, hu, mul_one]
  rw [square_apply, h, mul_assoc U, ntr_mul_comm U, mul_assoc X, hu, mul_one]
  rfl

lemma embed [Nonempty ι] [Nonempty κ] (F : Mat ι →ₐ[ℂ] Mat κ) (Y : Mat κ)
    (h : ∀ X, ntr (Y * F X) = 0)
    (h₂ : ∀ X, ntr (Y*Y * F X) = ntr (Y*Y) * ntr X) (T X : Mat ι) :
    square (Y + F T) (F X) = square T X := by
  have ht (A : Mat ι) : ntr (F A) = ntr A :=
    ntr_embedding F.toLinearMap (map_one F) (map_mul F) A
  have eq (A : Mat ι) : ntr ((Y + F T)*(Y + F T) * F A) =
      ntr (Y*Y) * ntr A + ntr (T*T*A) := by
    rw [add_mul, mul_add, mul_add, add_mul, add_mul, add_mul, ntr_add, ntr_add,
      ntr_add, h₂, mul_assoc Y (F T), ← map_mul, h, mul_assoc (F T) Y,
      ntr_mul_comm (F T), mul_assoc Y (F A), ← map_mul, h, ← map_mul, ← map_mul,
      ht, add_zero, zero_add]
  have e := eq 1
  rw [map_one, ntr_one, mul_one, mul_one, mul_one] at e
  rw [square_apply, eq, e, ht, square_apply]
  ring

end Trace

variable {N d : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)} {U : Two d}

lemma trace_left (h : Invariant V U) (X : One d) :
    ntr ((X ⊗ₖ 1) * U) = ntr X * ntr U := by
  obtain ⟨z,hz⟩ := V.irred (trR U) (by
    intro a
    have e := congrArg trR (h a)
    rw [mul_add, add_mul, trR_add, trR_add, trR_mul_kron, trR_kron_mul,
      trR_one_kron_comm] at e
    exact add_right_cancel e)
  rw [← Kpz.LaxChain.ntr_trR, trR_kron_mul, ← Kpz.LaxChain.ntr_trR U,
    hz, ntr_smul, ntr_one, mul_smul_comm, mul_one, mul_one, ntr_smul, mul_comm]

lemma trace_right (h : Invariant V U) (X : One d) :
    ntr ((1 ⊗ₖ X) * U) = ntr X * ntr U := by
  obtain ⟨z,hz⟩ := V.irred (trL U) (by
    intro a
    have e := congrArg trL (h a)
    rw [mul_add, add_mul, trL_add, trL_add, trL_mul_one_kron, trL_one_kron_mul,
      trL_kron_one_comm] at e
    exact add_left_cancel e)
  rw [← Kpz.Yangian.ntr_trL, trL_one_kron_mul, ← Kpz.Yangian.ntr_trL U,
    hz, ntr_smul, ntr_one, mul_smul_comm, mul_one, mul_one, ntr_smul, mul_comm]

lemma pair (h : Invariant V U) {q : One d} (hq : ntr q = 0) :
    square (total q) U = 2 * ntr ((q ⊗ₖ q) * U) := by
  simp only [square_apply,total_apply,add_mul,mul_add,← mul_kronecker_mul,mul_one,one_mul,
    ntr_add,trace_left h,trace_right h,ntr_kronecker,hq,ntr_one]
  ring

end SpinTrace
end Kpz.Yangian
