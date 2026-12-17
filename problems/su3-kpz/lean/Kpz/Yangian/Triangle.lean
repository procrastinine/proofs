import Kpz.Yangian.Pencil
import Kpz.LaxFamily.PermLax

/-!
# Three pair operators and the trace

Each site in a triangle of pair interactions occurs exactly twice.
Cyclicity on each factor therefore equates the traces of a product and
its reversal, with no commutativity or invertibility assumption.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped Kronecker

namespace Kpz.Yangian

abbrev Mat (ι : Type*) := Matrix ι ι ℂ
abbrev PairM (ι κ : Type*) := Mat (ι × κ)
abbrev TripleM (ι κ ρ : Type*) := Mat (ι × κ × ρ)

variable {ι κ ρ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ]

omit [DecidableEq ρ] in
lemma trace_last_comm (B : PairM ι ρ) (C : PairM κ ρ) (i i' : ι) (j j' : κ) :
    (∑ k, (emb13 B * emb23 C : TripleM ι κ ρ) (i,j,k) (i',j',k)) =
    ∑ k, (emb23 C * emb13 B : TripleM ι κ ρ) (i,j,k) (i',j',k) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, emb13_apply, emb23_apply, mul_ite,
    ite_mul, mul_zero, zero_mul, mul_one, one_mul]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_comm]
  simp only [mul_comm]

omit [DecidableEq ι] [DecidableEq κ] in
lemma trace_first_pair (A : PairM ι κ) (D : TripleM ι κ ρ) :
    trace (emb12 A * D) =
    ∑ i, ∑ j, ∑ i', ∑ j', A (i,j) (i',j') * ∑ k, D (i',j',k) (i,j,k) := by
  simp only [trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    emb12_apply, mul_ite, ite_mul, mul_zero, zero_mul, mul_one,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- The trace normalization for the Yang--Baxter equation. -/
theorem trace_triangle (A : PairM ι κ) (B : PairM ι ρ) (C : PairM κ ρ) :
    trace (emb12 A * emb13 B * emb23 C) = trace (emb23 C * emb13 B * emb12 A) := by
  rw [mul_assoc, trace_mul_comm (emb23 C * emb13 B), trace_first_pair, trace_first_pair]
  simp only [trace_last_comm]

section Commutants

variable {N : ℕ} {G : LieAlg N}

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
lemma kron_left_injective [Nonempty ι] :
    Function.Injective (fun B : Mat κ => (1 : Mat ι) ⊗ₖ B) := by
  intro M L he
  obtain ⟨i⟩ := ‹Nonempty ι›
  ext j k
  simpa only [kronecker_apply, one_apply_eq, one_mul] using
    congrFun (congrFun he (i,j)) (i,k)

/-- Schur's lemma on the first factor with arbitrary spectator space. -/
theorem first_commutant (A : Rep G ι) (D : PairM ι κ)
    (ha : ∀ a, D * (A.T a ⊗ₖ (1 : Mat κ)) = (A.T a ⊗ₖ 1) * D) :
    ∃ B : Mat κ, D = (1 : Mat ι) ⊗ₖ B := by
  have he (j k : κ) : ∃ z : ℂ, Matrix.of (fun i i' => D (i,j) (i',k)) = z • 1 := by
    apply A.irred
    intro a
    ext i i'
    have hh := congrFun (congrFun (ha a) (i,j)) (i',k)
    rw [mul_kron1_apply, kron1_mul_apply] at hh
    simpa only [Matrix.mul_apply, of_apply] using hh
  choose f hf using he
  refine ⟨Matrix.of f, ?_⟩
  ext ⟨i,j⟩ ⟨i',k⟩
  have h := congrFun (congrFun (hf j k) i) i'
  simpa only [of_apply, kronecker_apply, Matrix.smul_apply, smul_eq_mul, mul_comm] using h

/-- Simultaneous commutation with the two site Lie actions forces a scalar. -/
theorem pair_commutant [Nonempty ι] (A : Rep G ι) (B : Rep G κ) (D : PairM ι κ)
    (ha : ∀ a, D * (A.T a ⊗ₖ (1 : Mat κ)) = (A.T a ⊗ₖ 1) * D)
    (hb : ∀ a, D * ((1 : Mat ι) ⊗ₖ B.T a) = (1 ⊗ₖ B.T a) * D) :
    ∃ z : ℂ, D = z • 1 := by
  obtain ⟨M,rfl⟩ := first_commutant A D ha
  obtain ⟨z,hz⟩ := B.irred M (by
    intro a
    apply kron_left_injective (ι := ι)
    have hh := hb a
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, one_mul] at hh
    exact hh)
  exact ⟨z, by rw [hz, kronecker_smul, one_kronecker_one]⟩

/-- Simultaneous commutation with the three site Lie actions forces a scalar. -/
theorem triple_commutant [Nonempty ι] [Nonempty κ] (A : Rep G ι) (B : Rep G κ)
    (C : Rep G ρ) (D : TripleM ι κ ρ)
    (ha : ∀ a, D * (A.T a ⊗ₖ (1 : PairM κ ρ)) = (A.T a ⊗ₖ 1) * D)
    (hb : ∀ a, D * ((1 : Mat ι) ⊗ₖ (B.T a ⊗ₖ (1 : Mat ρ))) =
      (1 ⊗ₖ (B.T a ⊗ₖ 1)) * D)
    (hc : ∀ a, D * ((1 : Mat ι) ⊗ₖ ((1 : Mat κ) ⊗ₖ C.T a)) =
      (1 ⊗ₖ (1 ⊗ₖ C.T a)) * D) :
    ∃ z : ℂ, D = z • 1 := by
  obtain ⟨M,rfl⟩ := first_commutant A D ha
  obtain ⟨z,hz⟩ := pair_commutant B C M (by
    intro a
    apply kron_left_injective (ι := ι)
    have hh := hb a
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, one_mul] at hh
    exact hh) (by
    intro a
    apply kron_left_injective (ι := ι)
    have hh := hc a
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, one_mul] at hh
    exact hh)
  exact ⟨z, by rw [hz, kronecker_smul, one_kronecker_one]⟩

end Commutants

end Kpz.Yangian
