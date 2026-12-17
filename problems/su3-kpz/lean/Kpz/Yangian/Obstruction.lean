import Kpz.Yangian.Cartan

/-!
# The commuting-root obstruction for a passing bond

For Cartan generators H and H′, the commutator of their two
weighted root operators is an on-site symmetry by the coproduct
identity and the two-site test. Its pairing with every generator and
its trace vanish. The full symmetry theorem therefore forces zero.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped Kronecker

namespace Kpz.Yangian

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {I J : Type*} [Fintype I] [Fintype J] {h : Two d}

lemma Invariant.onSite_image (hi : Invariant V h) {M : One d} (hm : M ∈ lieImage V) :
    OnSite h M := by
  obtain ⟨v,rfl⟩ := hm
  exact hi.onSite_lc v

lemma contrast_bracket (A B : One d) :
    adM (contrast A) (contrast B) = total (adM A B) := by
  simp only [ad_apply, contrast_apply, total_apply, sub_mul, mul_sub,
    ← mul_kronecker_mul, one_mul, mul_one, sub_kron, kron_sub]
  abel

lemma coupling_contrast {A : One d} (ha : A ∈ lieImage V) :
    adM (coupling V) (contrast A) = (2 : ℂ) • oriented V A := by
  have he := ad_eq_zero ((coupling_invariant V).onSite_image ha)
  rw [total_apply, map_add] at he
  rw [contrast_apply, map_sub, eq_neg_of_add_eq_zero_right he, sub_neg_eq_add,
    two_smul, oriented_apply]

lemma oriented_commuting {A B : One d} (ha : A ∈ lieImage V) (hb : B ∈ lieImage V)
    (hc : adM A B = 0) :
    adM (contrast A) (oriented V B) = adM (contrast B) (oriented V A) := by
  have he : adM (contrast A) (contrast B) = 0 := by rw [contrast_bracket, hc, map_zero]
  apply smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0)
  dsimp only
  rw [← map_smul (adM (contrast A)), ← map_smul (adM (contrast B)),
    ← coupling_contrast hb, ← coupling_contrast ha,
    ad_skew (coupling V) (contrast B), ad_skew (coupling V) (contrast A), map_neg, map_neg,
    ad_comm (sub_eq_zero.mp he)]

lemma ad_derivation {ι : Type*} [Fintype ι] [DecidableEq ι] (A B C : Matrix ι ι ℂ) :
    adM A (adM B C) = adM (adM A B) C + adM B (adM A C) := by
  rw [ad_bracket, sub_add_cancel]

namespace RootBasis

variable (R : RootBasis V I J)

lemma delta_commutes (hi : Invariant V h) (hh : hᴴ = h) (u : J → ℝ) :
    adM h (R.deltaK u) = 0 := by
  rw [RootBrackets.deltaK, RootBrackets.weighted, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hm := hi.onSite_image (R.root i)
  have hf : OnSite h (R.F i) := hm.star hh
  rw [map_smul, ad_mul, ad_eq_zero hm, ad_eq_zero hf, mul_zero, zero_mul, zero_add, smul_zero]

variable {σ : ℝ} (ht : ∀ b, Test V h σ (V.T b))

include ht

lemma skew_test (a : I) :
    adM h (R.skew (R.w a)) = -(σ : ℂ) • contrast (R.H a) := by
  obtain ⟨v,hv⟩ := R.cartan a
  rw [R.skew_eq, ← hv, map_neg, test_span ht, neg_smul]

lemma skew_bracket (a b : I) :
    adM h (adM (R.skew (R.w a)) (R.skew (R.w b))) = 0 := by
  rw [ad_derivation, R.skew_test ht, R.skew_test ht, ad_smul_left, map_smul,
    R.skew_eq, R.skew_eq, map_neg, ad_skew (-oriented V (R.H a)), map_neg,
    neg_neg, oriented_commuting (R.cartan a) (R.cartan b) (R.abelian a b),
    smul_neg, neg_add_cancel]

theorem bracket_symmetry (hi : Invariant V h) (hh : hᴴ = h) (a b : I) :
    OnSite h (adM (R.K (R.w a)) (R.K (R.w b))) := by
  have he := R.toRootBrackets.coproduct (R.additive a) (R.additive b)
  rw [OnSite, ← sub_eq_zero, ← ad_apply, ← he, map_add, R.skew_bracket ht, add_zero,
    ad_comm (sub_eq_zero.mp (R.delta_commutes hi hh _)), R.delta_commutes hi hh, map_zero]

omit ht

theorem brackets_zero (hi : Invariant V h) (hh : hᴴ = h) (hV : V.cT ≠ 0)
    {σ : ℝ} (hσ : σ ≠ 0) (ht : ∀ b, Test V h σ (V.T b)) (a b : I) :
    adM (R.K (R.w a)) (R.K (R.w b)) = 0 := by
  apply scalar_trace_zero
  · exact scalar_of_orthogonal_symmetry hi hσ ht hV hh
      (R.bracket_symmetry ht hi hh a b) (R.bracket_orth hV _ _)
  · rw [ad_apply, trace_sub, trace_mul_comm, sub_self]

/-- The list of root values of a Cartan element with coordinates v. -/
def values (v : I → ℝ) (i : J) : ℝ := ∑ a, v a * R.w a i

lemma K_values (v : I → ℝ) :
    R.K (R.values v) = ∑ a, (v a : ℂ) • R.K (R.w a) := by
  simp only [RootBrackets.K, RootBrackets.weighted, values, Complex.ofReal_sum,
    Complex.ofReal_mul, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]

/-- The Cartan obstruction for all linear combinations of the Cartan
basis, starting from the test in just one spin direction. -/
theorem commuting_root_operators (hi : Invariant V h) (hh : hᴴ = h) (hV : V.cT ≠ 0)
    {σ : ℝ} {y : Fin N → ℝ} (hy : y ≠ 0) (hσ : σ ≠ 0)
    (ht : Test V h σ (V.act y)) (u v : I → ℝ) :
    R.K (R.values u) * R.K (R.values v) = R.K (R.values v) * R.K (R.values u) := by
  have hb (a : Fin N) : Test V h σ (V.T a) := by
    simpa only [V.act_single] using ht.all hi hy (Pi.single a 1)
  rw [← sub_eq_zero, ← ad_apply, R.K_values, R.K_values, ad_sum_left]
  simp only [ad_smul_left, map_sum, map_smul, R.brackets_zero hi hh hV hσ hb, smul_zero,
    Finset.sum_const_zero]

end RootBasis

end Kpz.Yangian
