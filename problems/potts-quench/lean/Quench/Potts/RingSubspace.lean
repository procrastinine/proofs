module

public import Quench.Potts.RingTrace

/-!
# Traces after separating an invariant auxiliary subspace

A line of constants can be removed independently at each site. One can
also change to coordinates on a smaller space when the remaining product
has its image in that space.
-/

@[expose] public section
noncomputable section

open Finset Matrix
namespace Quench.Potts

variable {C K : Type*} [Fintype C] [DecidableEq C] [CommRing K] {n : ℕ}

/-- A family of matrices acts by weights on the same subspace. -/
theorem ringProduct_weight (A : Fin n → Matrix C C K) (J : Matrix C C K)
    (d : Fin n → K) (h : ∀ i, A i * J = d i • J) :
    ringProduct A * J = (∏ i, d i) • J := by
  induction n with
  | zero => simp [ringProduct]
  | succ n ih =>
    rw [ringProduct_succ, Matrix.mul_assoc, ih _ (fun i => d i.succ) (fun i => h i.succ),
      Matrix.mul_smul, h, smul_smul, Fin.prod_univ_succ, mul_comm]

/-- Remove a common invariant line before taking the trace. -/
theorem ringProduct_quotient (hn : 0 < n) (A B : Fin n → Matrix C C K)
    (J : Matrix C C K) (d : Fin n → K) (ht : J.trace = 1)
    (ha : ∀ i, A i * J = d i • J) (hb : ∀ i, (1 - J) * A i = B i)
    (hk : ∀ i, B i * J = 0) :
    (ringProduct A).trace - (∏ i, d i) = (ringProduct B).trace := by
  have he : (1 - J) * ringProduct A = ringProduct B := by
    clear ht ha d
    induction n with
    | zero => exact absurd hn (lt_irrefl _)
    | succ n ih =>
      rw [ringProduct_succ A, ringProduct_succ B, ← Matrix.mul_assoc, hb]
      cases n with
      | zero => simp [ringProduct]
      | succ m =>
        rw [← ih (by omega) _ _ (fun i => hb i.succ) (fun i => hk i.succ),
          ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, hk, sub_zero]
  rw [← he, Matrix.sub_mul, Matrix.one_mul, trace_sub, trace_mul_comm J,
    ringProduct_weight _ _ _ ha, trace_smul, ht, smul_eq_mul, mul_one]

/-- A change to coordinates on a subspace, allowing rectangular matrices.
The coordinate maps need only compose to the identity on the smaller space. -/
theorem ringProduct_restrict {D : Type*} [Fintype D] [DecidableEq D]
    (hn : 0 < n) (A : Fin n → Matrix C C K) (B : Fin n → Matrix D D K)
    (P : Matrix C D K) (L : Matrix D C K) (hl : L * P = 1)
    (h : ∀ i, A i = P * B i * L) :
    (ringProduct A).trace = (ringProduct B).trace := by
  have he : ringProduct A = P * ringProduct B * L := by
    induction n with
    | zero => exact absurd hn (lt_irrefl _)
    | succ n ih =>
      rw [ringProduct_succ A, ringProduct_succ B, h]
      cases n with
      | zero => simp [ringProduct]
      | succ m =>
        rw [ih (by omega) _ _ (fun i => h i.succ), Matrix.mul_assoc (P * _), ← Matrix.mul_assoc L,
          ← Matrix.mul_assoc L, hl, Matrix.one_mul]
        simp only [Matrix.mul_assoc]
  rw [he, trace_mul_comm _ L, ← Matrix.mul_assoc, hl, Matrix.one_mul]

theorem ringProduct_smul (a : Fin n → K) (M : Fin n → Matrix C C K) :
    ringProduct (fun i => a i • M i) = (∏ i, a i) • ringProduct M := by
  induction n with
  | zero => simp [ringProduct]
  | succ n ih =>
    rw [ringProduct_succ, ih, ringProduct_succ M, Fin.prod_univ_succ, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]

end Quench.Potts
end
