import Kpz.Yangian.Triangle

/-!
# Separation of the three sites by one linear combination

For a line of rapidities with slopes 0, 1, 2 the additional generators
are the spins on sites two and three with coefficients 1 and 2. The Lie
brackets give coefficients 1 and 4. Together with the total spin they
separate all three sites.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped Kronecker

namespace Kpz.Yangian

variable {N : ℕ} {G : LieAlg N}
  {ι κ ρ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ]

/-- A linear combination of the two spin actions. -/
def weighted (A : Rep G ι) (B : Rep G κ) (z : ℂ) (a : Fin N) : PairM ι κ :=
  A.T a ⊗ₖ 1 + z • (1 ⊗ₖ B.T a)

lemma weighted_bracket (A : Rep G ι) (B : Rep G κ) (z : ℂ) (a b : Fin N) :
    adM (weighted A B z a) (weighted A B z b) =
      (A.T a * A.T b - A.T b * A.T a) ⊗ₖ (1 : Mat κ) +
      (z*z) • ((1 : Mat ι) ⊗ₖ (B.T a * B.T b - B.T b * B.T a)) := by
  simp only [ad_apply, weighted, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
    ← mul_kronecker_mul, one_mul, mul_one, kron_sub, sub_kron, smul_sub, smul_add, smul_smul]
  abel

/-- Contracting two brackets against the structure constants raises
each coefficient to its square. -/
lemma weighted_casimir (A : Rep G ι) (B : Rep G κ) (z : ℂ) (a : Fin N) :
    ∑ b, ∑ c, (G.f b c a : ℂ) • adM (weighted A B z b) (weighted A B z c) =
      (Complex.I * G.Cadj) • weighted A B (z*z) a := by
  have hs (b c : Fin N) (M : Mat κ) :
      (G.f b c a : ℂ) • (z*z) • ((1 : Mat ι) ⊗ₖ M) =
      (z*z) • ((1 : Mat ι) ⊗ₖ ((G.f b c a : ℂ) • M)) := by
    rw [kronecker_smul, smul_comm]
  simp only [weighted_bracket, smul_add, hs, Finset.sum_add_distrib]
  simp only [← smul_kronecker, ← sum_kron, ← kron_sum]
  rw [A.sum_f_comm, B.sum_f_comm, weighted, smul_kronecker, kronecker_smul,
    smul_add, smul_kronecker]

lemma weighted_casimir_right (B : Rep G κ) (C : Rep G ρ) (z : ℂ) (a : Fin N) :
    ∑ b, ∑ c, (G.f b c a : ℂ) • adM ((1 : Mat ι) ⊗ₖ weighted B C z b)
      ((1 : Mat ι) ⊗ₖ weighted B C z c) =
      (Complex.I * G.Cadj) • ((1 : Mat ι) ⊗ₖ weighted B C (z*z) a) := by
  simp only [ad_apply, ← mul_kronecker_mul, one_mul, ← kron_sub,
    ← kronecker_smul, ← kron_sum]
  simp_rw [← ad_apply, weighted_casimir]

/-- Commuting with the slope generators implies commutation with
the squared slope generators. -/
lemma comm_squared (B : Rep G κ) (C : Rep G ρ) (z : ℂ) (D : TripleM ι κ ρ)
    (hD : ∀ a, adM D ((1 : Mat ι) ⊗ₖ weighted B C z a) = 0) (a : Fin N) :
    adM D ((1 : Mat ι) ⊗ₖ weighted B C (z*z) a) = 0 := by
  have h := congrArg (adM D) (weighted_casimir_right (ι := ι) B C z a)
  simp only [map_sum, map_smul, ad_comm (sub_eq_zero.mp (hD _)), hD, map_zero, smul_zero,
    Finset.sum_const_zero] at h
  exact (smul_eq_zero.mp h.symm).resolve_left
    (mul_ne_zero Complex.I_ne_zero (by exact_mod_cast G.Cadj_pos.ne'))

variable (A : Rep G ι) (B : Rep G κ) (C : Rep G ρ)

def spinTotal (a : Fin N) : TripleM ι κ ρ :=
  A.T a ⊗ₖ 1 + 1 ⊗ₖ (B.T a ⊗ₖ 1) + 1 ⊗ₖ (1 ⊗ₖ C.T a)

def spinSlope (a : Fin N) : TripleM ι κ ρ :=
  1 ⊗ₖ weighted B C 2 a

theorem spin_separate [Nonempty ι] [Nonempty κ] [Nonempty ρ] (D : TripleM ι κ ρ)
    (ht : trace D = 0) (hs : ∀ a, adM (spinTotal A B C a) D = 0)
    (hw : ∀ a, adM (spinSlope B C a) D = 0) :
    D = 0 := by
  have h₁ (a : Fin N) : adM D ((1 : Mat ι) ⊗ₖ weighted B C 2 a) = 0 :=
    ad_eq_zero (sub_eq_zero.mp (hw a)).symm
  have h₂ := comm_squared B C 2 D h₁
  simp only [weighted, kronecker_add, kronecker_smul, map_add, map_smul] at h₁ h₂
  have hC (a : Fin N) : adM D ((1 : Mat ι) ⊗ₖ ((1 : Mat κ) ⊗ₖ C.T a)) = 0 := by
    have h := congrArg₂ (· - ·) (h₂ a) (h₁ a)
    rw [add_sub_add_left_eq_sub, ← sub_smul, sub_self] at h
    exact (smul_eq_zero.mp h).resolve_left (by norm_num)
  have hB (a : Fin N) : adM D ((1 : Mat ι) ⊗ₖ (B.T a ⊗ₖ (1 : Mat ρ))) = 0 := by
    simpa only [hC, smul_zero, add_zero] using h₁ a
  have hA (a : Fin N) : adM D (A.T a ⊗ₖ (1 : PairM κ ρ)) = 0 := by
    have hh := ad_eq_zero (sub_eq_zero.mp (hs a)).symm
    simpa only [spinTotal, map_add, hB, hC, add_zero] using hh
  obtain ⟨z,hz⟩ := triple_commutant A B C D (fun a => sub_eq_zero.mp (hA a))
    (fun a => sub_eq_zero.mp (hB a)) (fun a => sub_eq_zero.mp (hC a))
  rw [hz, trace_smul, trace_one, smul_eq_mul] at ht
  rw [hz, (mul_eq_zero.mp ht).resolve_right (by exact_mod_cast Fintype.card_pos.ne'), zero_smul]

end Kpz.Yangian
