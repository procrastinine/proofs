import Kpz.Yangian.RootIdentity
import Kpz.Yangian.Orbit

/-!
# Cartan and root coordinates for the canonical coupling

A normalized basis describes the split Casimir as the sum over
Cartan directions and both orientations of each positive root.
The weighted skew pair is therefore its commutator with a Cartan
operator on one leg. The bracket of two weighted on-site operators
is orthogonal to the entire Lie image.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped Kronecker

namespace Kpz.Yangian

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {I J : Type*} [Fintype I] [Fintype J]

/-- Matrix data in a normalized root basis. The indices I and J
label an orthonormal Hermitian Cartan basis and the positive roots,
respectively. -/
structure RootBasis (V : Rep G (Fin d)) (I J : Type*) [Fintype I] [Fintype J]
    extends RootBrackets d J where
  H : I → One d
  w : I → J → ℝ
  cartan : ∀ a, H a ∈ lieImage V
  root : ∀ i, E i ∈ lieImage V
  herm : ∀ a, (H a)ᴴ = H a
  abelian : ∀ a b, adM (H a) (H b) = 0
  eig : ∀ a i, adM (H a) (E i) = (w a i : ℂ) • E i
  nonzero : ∀ i, ∃ a, w a i ≠ 0
  additive : ∀ a, toRootBrackets.Weight (w a)
  dual_basis : coupling V =
    (∑ a, H a ⊗ₖ H a) + ∑ i, (E i ⊗ₖ (E i)ᴴ + (E i)ᴴ ⊗ₖ E i)

namespace RootBasis

variable (R : RootBasis V I J)

lemma eig_lower (a : I) (i : J) :
    adM (R.H a) (R.F i) = -(R.w a i : ℂ) • R.F i := by
  have he := congrArg Matrix.conjTranspose (R.eig a i)
  rw [ad_apply, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, R.herm,
    conjTranspose_smul, Complex.star_def, Complex.conj_ofReal] at he
  rw [RootBrackets.F, ad_apply, neg_smul, ← he, neg_sub]

lemma preserves (a : I) (u : J → ℝ) : adM (R.H a) (R.K u) = 0 := by
  have he (i : J) : adM (R.H a) (R.block i) = 0 := by
    rw [RootBrackets.block, ad_mul, R.eig_lower, R.eig, smul_mul_assoc, mul_smul_comm,
      neg_smul, neg_add_cancel]
  simp only [RootBrackets.K, RootBrackets.weighted, map_sum, map_smul, he,
    smul_zero, Finset.sum_const_zero]

lemma skew_eq (a : I) : R.skew (R.w a) = -oriented V (R.H a) := by
  rw [oriented_apply, ad_skew, neg_neg, R.dual_basis, map_add, map_sum, map_sum]
  have he (i : J) :
      adM (R.H a ⊗ₖ (1 : One d)) (R.E i ⊗ₖ (R.E i)ᴴ + (R.E i)ᴴ ⊗ₖ R.E i) =
      (R.w a i : ℂ) • R.step i - (R.w a i : ℂ) • flip (R.step i) := by
    change adM _ (R.E i ⊗ₖ R.F i + R.F i ⊗ₖ R.E i) = _
    rw [map_add, ad_first_kron, ad_first_kron, R.eig, R.eig_lower,
      smul_kronecker, smul_kronecker, neg_smul, RootBrackets.step, flip_kron,
      sub_eq_add_neg]
  simp only [he, ad_first_kron, R.abelian, zero_kronecker, Finset.sum_const_zero,
    zero_add, RootBrackets.skew, RootBrackets.raised, RootBrackets.weighted, map_sum,
    map_smul, Finset.sum_sub_distrib]

lemma orth_weight_zero {L X H : One d} {c : ℂ} (hc : c ≠ 0)
    (hx : adM H X = c • X) (hl : adM H L = 0) : ntr (X * L) = 0 := by
  have he := ntr_ad H X L
  rw [hx, hl, smul_mul_assoc, ntr_smul, mul_zero, ntr_eq_zero_of_trace _ (trace_zero _ _), neg_zero] at he
  exact (mul_eq_zero.mp he).resolve_left hc

lemma orthogonal (hV : V.cT ≠ 0) {L : One d}
    (hc : ∀ a, adM (R.H a) L = 0) (ht : ∀ a, ntr (R.H a * L) = 0) : OrthLie V L := by
  have hp (i : J) : ntr (R.E i * L) = 0 := by
    obtain ⟨a,ha⟩ := R.nonzero i
    exact orth_weight_zero (by exact_mod_cast ha) (R.eig a i) (hc a)
  have hm (i : J) : ntr ((R.E i)ᴴ * L) = 0 := by
    obtain ⟨a,ha⟩ := R.nonzero i
    exact orth_weight_zero (neg_ne_zero.mpr (by exact_mod_cast ha)) (R.eig_lower a i) (hc a)
  have he : trR (coupling V * ((1 : One d) ⊗ₖ L)) = 0 := by
    rw [R.dual_basis]
    simp only [add_mul, Finset.sum_mul, trR_add, trR_sum, ← mul_kronecker_mul,
      trR_kron, ht, hp, hm, zero_smul, Finset.sum_const_zero, add_zero]
  rw [coupling, Finset.sum_mul, trR_sum] at he
  simp only [← mul_kronecker_mul, mul_one, trR_kron] at he
  intro b
  have hf := congrArg (fun X : One d => ntr (V.T b * X)) he
  simp only [Finset.mul_sum, ntr_sum, mul_smul_comm, ntr_smul, V.trace_orth,
    mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ntr_eq_zero_of_trace _ (trace_zero _ _)] at hf
  exact (mul_eq_zero.mp hf).resolve_right (by exact_mod_cast hV)

lemma bracket_orth (hV : V.cT ≠ 0) (u v : J → ℝ) :
    OrthLie V (adM (R.K u) (R.K v)) := by
  apply R.orthogonal hV
  · intro a
    rw [ad_comm (sub_eq_zero.mp (R.preserves a u)), R.preserves, map_zero]
  · intro a
    rw [← ntr_ad_swap, R.preserves, zero_mul, ntr_eq_zero_of_trace _ (trace_zero _ _)]

end RootBasis

end Kpz.Yangian
