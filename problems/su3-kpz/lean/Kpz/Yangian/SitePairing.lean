import Kpz.Yangian.MovingPairs

/-!
# Extending the trace pairing to all on-site symmetries

The local test states that the commutator with the bond sends an
oriented pair to a spin difference. Conversely the oriented pair
lies in the range of that commutator, so its trace pairing with a
matrix is determined solely by the commutator of that matrix with the
bond. Equivariance and perfection of the Lie algebra then give the
pairing for differences of any on-site symmetries.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped Kronecker

namespace Kpz.Yangian

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
  {L M : One d} {h D : Two d} {σ : ℝ}

lemma preimage_ad (hl : OnSite h L) (hd : adM h D = (σ : ℂ) • contrast M) :
    adM h (adM (total L) D) = (σ : ℂ) • contrast (adM L M) := by
  rw [ad_comm hl, hd, map_smul, ad_contrast]

variable (hi : Invariant V h) (hσ : σ ≠ 0) (ht : ∀ a, Test V h σ (V.T a))

include ht

lemma test_span (v : Fin N → ℂ) :
    adM h (oriented V (V.lc v)) = (σ : ℂ) • contrast (V.lc v) := by
  rw [Rep.lc_apply, map_sum, map_sum, map_sum, smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, map_smul, map_smul, smul_comm]
  exact congrArg (fun X : Two d => v a • X) (ht a)

include hi hσ

/-- The oriented pairs themselves belong to the range of the bond
commutator. This uses only the local test and invariance. -/
theorem oriented_range (a : Fin N) : ∃ W, adM h W = oriented V (V.T a) := by
  have hp : 2 * (σ : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast hσ)
  have hd := (coupling_invariant V).difference (Pi.single a 1)
  rw [V.act_single] at hd
  refine ⟨(2*(σ : ℂ))⁻¹ • adM (coupling V) (oriented V (V.T a)), ?_⟩
  rw [map_smul, ad_comm hi.comm_coupling, oriented_apply, ht, map_smul, hd,
    smul_smul (σ : ℂ), mul_comm (σ : ℂ), inv_smul_smul₀ hp]

lemma kernel_pairing (hD : adM h D = 0) (a : Fin N) : ntr (oriented V (V.T a) * D) = 0 := by
  obtain ⟨W,hW⟩ := oriented_range hi hσ ht a
  rw [← hW, ntr_ad, hD, mul_zero, ntr_eq_zero_of_trace _ (trace_zero _ _), neg_zero]

lemma orthogonal_bracket_pairing (hm : OnSite h M) (ho : OrthLie V M)
    (hd : adM h D = (σ : ℂ) • contrast M) (a b : Fin N) :
    ntr (oriented V (adM (V.T b) (V.T a)) * D) = 0 := by
  have hk : adM h (adM (total (V.T b)) D + adM (total M) (oriented V (V.T b))) = 0 := by
    have hb : adM h (oriented V (V.T b)) = (σ : ℂ) • contrast (V.T b) := ht b
    rw [map_add, preimage_ad (hi.onSite b) hd, preimage_ad hm hb, ad_skew (V.T b),
      map_neg, smul_neg, neg_add_cancel]
  have he := kernel_pairing hi hσ ht hk a
  rw [mul_add, ntr_add, variation_cross a b ho, add_zero] at he
  rw [← ad_oriented, ntr_ad, he, neg_zero]

theorem orthogonal_pairing (hm : OnSite h M) (ho : OrthLie V M)
    (hd : adM h D = (σ : ℂ) • contrast M) (a : Fin N) :
    ntr (oriented V (V.T a) * D) = 0 := by
  have hne : Complex.I * (G.Cadj : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (by exact_mod_cast G.Cadj_pos.ne')
  refine (mul_eq_zero.mp ?_).resolve_left hne
  rw [← ntr_smul, ← smul_mul_assoc, ← map_smul, ← V.sum_f_comm]
  simp only [map_sum, map_smul, Finset.sum_mul, smul_mul_assoc, ntr_sum, ntr_smul,
    ← ad_apply, orthogonal_bracket_pairing hi hσ ht hm ho hd, mul_zero, sum_const_zero]

/-- Pairing with an oriented spin determines the Lie component of an
arbitrary symmetry appearing on the right side of the divergence. -/
theorem symmetry_pairing (hV : V.cT ≠ 0) (hm : OnSite h M)
    (hd : adM h D = (σ : ℂ) • contrast M) (a : Fin N) :
    ntr (oriented V (V.T a) * D) = -adjScale V * ntr (V.T a * M) := by
  obtain ⟨v,hv⟩ := orth_decomposition V hV M
  have hp : adM h (D - oriented V (V.lc v)) = (σ : ℂ) • contrast (M - V.lc v) := by
    rw [map_sub, map_sub, hd, test_span ht, smul_sub]
  have ho := orthogonal_pairing hi hσ ht (hm.sub (hi.onSite_lc v)) hv hp a
  have hh := hv a
  rw [mul_sub, ntr_sub] at hh ho
  rw [sub_eq_zero.mp ho, oriented_metric, sub_eq_zero.mp hh]

/-- Equivariance predicts a single copy of the contraction constant
for the simultaneous variation. -/
theorem forced_variation (hV : V.cT ≠ 0) (hl : OnSite h L) (hm : OnSite h M)
    (a : Fin N) :
    ntr (adM (total L) (oriented V (V.T a)) * adM (total M) (oriented V (V.T a))) =
      -adjScale V * ntr (adM L (V.T a) * adM M (V.T a)) := by
  have ha : adM h (oriented V (V.T a)) = (σ : ℂ) • contrast (V.T a) := ht a
  have hu := symmetry_pairing hi hσ ht hV (hl.bracket (hm.bracket (hi.onSite a)))
    (preimage_ad hl (preimage_ad hm ha)) a
  rw [ntr_ad, ntr_ad L, hu]
  ring

/-- The second copy of the contraction on the two legs forces vanishing
on the orthogonal complement of the Lie algebra. -/
theorem vanishing_contraction (hV : V.cT ≠ 0) (hl : OnSite h L) (hm : OnSite h M)
    (hol : OrthLie V L) (hom : OrthLie V M) :
    ∑ a, ntr (adM L (V.T a) * adM M (V.T a)) = 0 := by
  have he := variation_metric hol hom
  simp_rw [forced_variation hi hσ ht hV hl hm, ← Finset.mul_sum] at he
  have hc : adjScale V ≠ 0 :=
    mul_ne_zero (by exact_mod_cast G.Cadj_pos.ne') (by exact_mod_cast hV)
  refine (mul_eq_zero.mp ?_).resolve_left hc
  linear_combination he


theorem scalar_of_orthogonal_symmetry (hV : V.cT ≠ 0) (hh : hᴴ = h)
    (hl : OnSite h L) (ho : OrthLie V L) : ∃ c : ℂ, L = c • 1 := by
  have he := vanishing_contraction hi hσ ht hV (hl.star hh) hl ho.star ho
  have hstar (a : Fin N) : adM Lᴴ (V.T a) = -(adM L (V.T a))ᴴ := by
    rw [ad_apply, ad_apply, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
      V.herm, neg_sub]
  have hneg (M : One d) : ntr (-M) = -ntr M := by
    simp only [ntr, trace_neg, mul_neg]
  simp only [hstar, neg_mul, hneg, Finset.sum_neg_distrib, neg_eq_zero] at he
  have hr := congrArg Complex.re he
  rw [Complex.re_sum, Complex.zero_re] at hr
  apply V.irred
  intro a
  apply sub_eq_zero.mp
  apply eq_zero_of_re_ntr_conjTranspose_mul_self (adM L (V.T a))
  exact (Finset.single_le_sum
    (f := fun b => (ntr ((adM L (V.T b))ᴴ * adM L (V.T b))).re)
    (fun b _ => re_ntr_conjTranspose_mul_self_nonneg _) (Finset.mem_univ a)).trans hr.le

omit ht hi hσ in
/-- The full on-site symmetry algebra is the original Lie image plus
scalars. The proof is independent of the rank of the Lie algebra. -/
theorem Test.full_symmetry (hd : 2 ≤ d) (hh : hᴴ = h) (hi : Invariant V h)
    {y : Fin N → ℝ} (hy : y ≠ 0) (hσ : σ ≠ 0) (ht : Test V h σ (V.act y))
    (M : One d) :
    OnSite h M ↔ ∃ (v : Fin N → ℂ) (z : ℂ), M = V.lc v + z • 1 := by
  constructor
  · intro hm
    have hV : V.cT ≠ 0 := (V.cT_pos ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)).ne'
    obtain ⟨v,hv⟩ := orth_decomposition V hV M
    have hb (a : Fin N) : Test V h σ (V.T a) := by
      simpa only [V.act_single] using ht.all hi hy (Pi.single a 1)
    obtain ⟨z,hz⟩ := scalar_of_orthogonal_symmetry hi hσ hb hV hh
      (hm.sub (hi.onSite_lc v)) hv
    exact ⟨v,z, by rw [add_comm]; exact sub_eq_iff_eq_add.mp hz⟩
  · rintro ⟨v,z,rfl⟩
    have hv : h * total (V.lc v) = total (V.lc v) * h := hi.onSite_lc v
    rw [OnSite, map_add, map_smul, mul_add, add_mul, hv, total_apply (1 : One d),
      one_kronecker_one, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, one_mul]

end Kpz.Yangian
