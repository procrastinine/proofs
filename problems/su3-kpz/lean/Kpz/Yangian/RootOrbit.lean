import Kpz.Yangian.VectorWeight
import Kpz.Yangian.Orbit

/-!
# Detecting a Lie functional in one adjoint orbit

For any nonzero Cartan direction it suffices to test the
coroots of the roots that do not vanish on that direction.
The proof applies simplicity to the tangent space of the orbit.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily

namespace Kpz.Yangian
namespace RootBasis

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {I J : Type*} [Fintype I] [Fintype J]
    {R : RootBasis V I J} {θ : J} {u w : I → ℝ}
    {x : Matrix (Fin d) Unit ℂ} {ν : I → ℝ}

theorem orbit_scalar {A Z : One d} (hA : A ∈ lieImage V) (hV : V.cT ≠ 0)
    (ha : Aᴴ = A) (hn : A ≠ 0)
    (hc : ∀ b, adM Z (adM A (V.T b)) = 0) : ∃ z : ℂ, Z = z • 1 := by
  obtain ⟨y, rfl⟩ := hA
  have hy := V.lc_eq_act_of_herm hV ha
  have hi : Invariant V (total Z) := by
    apply invariant_of_brackets (by rwa [← hy] : V.act (fun b => (y b).re) ≠ 0)
    intro b
    rw [ad_total, ← hy, ad_skew (V.T b), map_neg, hc, neg_zero, map_zero]
  apply V.irred
  intro b
  have he := congrArg contractPair (hi b)
  have hf : contractPair (total (adM Z (V.T b))) = 0 := by
    rw [← ad_total, ad_apply, map_sub, sub_eq_zero]
    exact he
  rw [total_apply, map_add, contractPair_kron, contractPair_kron, Matrix.mul_one,
    Matrix.one_mul, ← two_smul ℂ] at hf
  exact sub_eq_zero.mp ((smul_eq_zero.mp hf).resolve_left two_ne_zero)

/-- The trace-dual representative of a linear functional on the Cartan
directions. -/
def dualH (R : RootBasis V I J) (L : One d →ₗ[ℂ] ℂ) := ∑ a, L (R.H a) • R.H a

lemma dualH_eig (R : RootBasis V I J) (L : One d →ₗ[ℂ] ℂ) (j : J) :
    adM (R.dualH L) (R.E j) = L (R.linearH (R.rootWeight j)) • R.E j := by
  simp only [dualH, linearH, rootWeight, ad_sum_left, ad_smul_left, R.eig,
    map_sum, map_smul, smul_eq_mul, Finset.sum_smul, smul_smul, mul_comm (L (R.H _))]

lemma dualH_lower (R : RootBasis V I J) (L : One d →ₗ[ℂ] ℂ) (j : J) :
    adM (R.dualH L) (R.F j) = -L (R.linearH (R.rootWeight j)) • R.F j := by
  simp only [dualH, linearH, rootWeight, ad_sum_left, ad_smul_left, R.eig_lower,
    map_sum, map_smul, smul_eq_mul, Finset.sum_smul, smul_smul, smul_neg,
    mul_comm (L (R.H _)), neg_smul, Finset.sum_neg_distrib]

lemma linearH_lower (R : RootBasis V I J) (w : I → ℝ) (j : J) :
    adM (R.linearH w) (R.F j) = -(R.values w j : ℂ) • R.F j := by
  simp only [linearH, values, ad_sum_left, ad_smul_left, R.eig_lower, Complex.ofReal_sum,
    Complex.ofReal_mul, Finset.sum_smul, smul_smul, smul_neg, neg_smul, Finset.sum_neg_distrib]

theorem tangent_scalar (hV : V.cT ≠ 0) (hn : R.linearH w ≠ 0)
    (L : One d →ₗ[ℂ] ℂ)
    (h : ∀ j, R.values w j ≠ 0 → L (R.linearH (R.rootWeight j)) = 0) :
    ∃ z : ℂ, R.dualH L = z • 1 := by
  have hw : R.linearH w ∈ lieImage V :=
    Submodule.sum_mem _ fun a _ => (lieImage V).smul_mem _ (R.cartan a)
  have hh : (R.linearH w)ᴴ = R.linearH w := by
    simp only [linearH, conjTranspose_sum, conjTranspose_smul, R.herm, Complex.star_def,
      Complex.conj_ofReal]
  apply orbit_scalar hw hV hh hn
  have hc (a : I) : adM (R.linearH w) (R.H a) = 0 := by
    simp only [linearH, ad_sum_left, ad_smul_left, R.abelian, smul_zero, Finset.sum_const_zero]
  have hr (j : J) : adM (R.dualH L) (adM (R.linearH w) (R.E j)) = 0 := by
    rw [R.linearH_eig, map_smul, R.dualH_eig]
    by_cases hz : R.values w j = 0
    · rw [hz, Complex.ofReal_zero, zero_smul]
    rw [h j hz, zero_smul, smul_zero]
  have hf (j : J) : adM (R.dualH L) (adM (R.linearH w) (R.F j)) = 0 := by
    rw [R.linearH_lower, map_smul, R.dualH_lower]
    by_cases hz : R.values w j = 0
    · rw [hz, Complex.ofReal_zero, neg_zero, zero_smul]
    rw [h j hz, neg_zero, zero_smul, smul_zero]
  intro b
  have hm : (V.cT : ℂ) ≠ 0 := by exact_mod_cast hV
  apply (smul_eq_zero.mp (show (V.cT : ℂ) •
    adM (R.dualH L) (adM (R.linearH w) (V.T b)) = 0 from ?_)).resolve_left hm
  rw [← map_smul, ← map_smul, R.spin_expansion]
  simp only [map_add, map_sum, map_smul, hc, hr, hf, map_zero, smul_zero,
    Finset.sum_const_zero, add_zero]

lemma functional_zero (R : RootBasis V I J) (hV : V.cT ≠ 0)
    {L : One d →ₗ[ℂ] ℂ} (hz : ∃ z : ℂ, R.dualH L = z • 1)
    (he : ∀ j, L (R.E j) = 0) (hf : ∀ j, L (R.F j) = 0)
    {B : One d} (hb : B ∈ lieImage V) : L B = 0 := by
  obtain ⟨u, rfl⟩ := hb
  obtain ⟨z,hz⟩ := hz
  have hn : (V.cT : ℂ) ≠ 0 := by exact_mod_cast hV
  rw [V.lc_apply, map_sum]
  refine Finset.sum_eq_zero fun b _ => ?_
  have hsp : L (V.T b) = 0 := by
    have hh := congrArg L (R.spin_expansion b)
    simp only [map_smul, map_add, map_sum, smul_eq_mul, he, hf, mul_zero, add_zero,
      Finset.sum_const_zero] at hh
    have ht : ntr (R.dualH L * V.T b) = 0 := by
      rw [hz, smul_mul_assoc, one_mul, ntr_smul, V.ntr_T, mul_zero]
    simp only [dualH, Finset.sum_mul, smul_mul_assoc, ntr_sum, ntr_smul,
      mul_comm (L (R.H _))] at ht
    exact (mul_eq_zero.mp (hh.trans ht)).resolve_left hn
  rw [map_smul, hsp, smul_zero]

end RootBasis
end Kpz.Yangian
