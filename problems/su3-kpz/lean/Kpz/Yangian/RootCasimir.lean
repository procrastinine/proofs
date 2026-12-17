import Kpz.Yangian.Obstruction

/-!
# Casimir reduction for a Cartan element

Multiplication takes the split Casimir to the scalar site
Casimir. Reordering the root factors then gives the unweighted
sum of FᵢEᵢ as a scalar plus a polynomial in the Cartan operators.
In particular, it commutes with every operator preserving weights.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped Kronecker

namespace Kpz.Yangian

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {I J : Type*} [Fintype I] [Fintype J]

/-- Contraction of the middle matrix indices on a tensor square. -/
def contractPair : Two d →ₗ[ℂ] One d where
  toFun M := Matrix.of fun i j => ∑ k, M (i,k) (k,j)
  map_add' A B := by ext; simp [Finset.sum_add_distrib]
  map_smul' z A := by ext; simp [Finset.mul_sum]

lemma contractPair_kron (A B : One d) : contractPair (A ⊗ₖ B) = A * B := by
  ext i j
  simp [contractPair, Matrix.mul_apply]

lemma lieImage_star {A : One d} (ha : A ∈ lieImage V) : Aᴴ ∈ lieImage V := by
  obtain ⟨u,rfl⟩ := ha
  refine ⟨star u, ?_⟩
  simp only [V.lc_apply, conjTranspose_sum, conjTranspose_smul, V.herm, Pi.star_apply]

lemma coupling_project {A : One d} (ha : A ∈ lieImage V) :
    trR (coupling V * ((1 : One d) ⊗ₖ A)) = (V.cT : ℂ) • A := by
  obtain ⟨u,rfl⟩ := ha
  simp only [coupling, V.lc_apply, Finset.sum_mul, trR_sum, ← mul_kronecker_mul,
    mul_one, trR_kron, Finset.mul_sum, ntr_sum, mul_smul_comm, ntr_smul, V.trace_orth,
    mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.smul_sum, smul_smul, mul_comm (V.cT : ℂ)]

namespace RootBasis

variable (R : RootBasis V I J)

theorem cartan_projection {A : One d} (ha : A ∈ lieImage V)
    (hw : ∀ a, adM (R.H a) A = 0) :
    (V.cT : ℂ) • A = ∑ a, ntr (R.H a * A) • R.H a := by
  have hp (i : J) : ntr (R.E i * A) = 0 := by
    obtain ⟨a,he⟩ := R.nonzero i
    exact orth_weight_zero (by exact_mod_cast he) (R.eig a i) (hw a)
  have hm (i : J) : ntr ((R.E i)ᴴ * A) = 0 := by
    obtain ⟨a,he⟩ := R.nonzero i
    exact orth_weight_zero (neg_ne_zero.mpr (by exact_mod_cast he)) (R.eig_lower a i) (hw a)
  have he := coupling_project ha
  rw [R.dual_basis] at he
  simp only [add_mul, Finset.sum_mul, trR_add, trR_sum, ← mul_kronecker_mul,
    trR_kron, hp, hm, zero_smul, Finset.sum_const_zero, add_zero, mul_one] at he
  exact he.symm

theorem cartan_span (hV : V.cT ≠ 0) {A : One d} (ha : A ∈ lieImage V)
    (hw : ∀ a, adM (R.H a) A = 0) :
    ∃ z : I → ℂ, A = ∑ a, z a • R.H a := by
  have he := (R.cartan_projection ha hw).symm
  refine ⟨fun a => (V.cT : ℂ)⁻¹ * ntr (R.H a * A), ?_⟩
  simp only [← smul_smul, ← Finset.smul_sum, he,
    inv_smul_smul₀ (by exact_mod_cast hV : (V.cT : ℂ) ≠ 0)]

lemma coroot (hV : V.cT ≠ 0) (i : J) :
    ∃ z : I → ℂ, adM (R.E i) (R.F i) = ∑ a, z a • R.H a := by
  apply R.cartan_span hV (lieImage_ad (R.root i) (lieImage_star (R.root i)))
  intro a
  change adM _ (adM (R.E i) (R.F i)) = 0
  rw [ad_derivation, R.eig, R.eig_lower, ad_smul_left, map_smul, neg_smul, add_neg_cancel]

theorem block_casimir :
    ∃ z : ℂ, (∑ a, R.H a * R.H a) +
      ∑ i, (adM (R.E i) (R.F i) + (2 : ℂ) • R.block i) = z • 1 := by
  obtain ⟨z,hz⟩ := site_casimir V
  have he := congrArg contractPair R.dual_basis
  simp only [coupling, map_sum, map_add, contractPair_kron, hz] at he
  refine ⟨z, Eq.trans ?_ he.symm⟩
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ad_apply, RootBrackets.block, RootBrackets.F, two_smul]
  abel

theorem commute_sum (hV : V.cT ≠ 0) {A : One d} (hw : ∀ a, adM (R.H a) A = 0) :
    A * (∑ i, R.block i) = (∑ i, R.block i) * A := by
  have ha (a : I) : adM A (R.H a) = 0 := by rw [ad_skew, hw, neg_zero]
  have hc (i : J) : adM A (adM (R.E i) (R.F i)) = 0 := by
    obtain ⟨z,hz⟩ := R.coroot hV i
    rw [hz]
    simp only [map_sum, map_smul, ha, smul_zero, Finset.sum_const_zero]
  obtain ⟨z,hz⟩ := R.block_casimir
  have he := congrArg (adM A) hz
  have hi : adM A 1 = 0 := by rw [ad_apply, mul_one, one_mul, sub_self]
  simp only [map_sum, map_add, ad_mul, ha, zero_mul, mul_zero, hc, map_smul, zero_add,
    Finset.sum_const_zero, hi, smul_zero, ← Finset.smul_sum] at he
  rw [← sub_eq_zero, ← ad_apply, map_sum]
  exact (smul_eq_zero.mp he).resolve_left (by norm_num)

end RootBasis

end Kpz.Yangian
