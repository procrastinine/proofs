import Kpz.Yangian.SplitProduct

/-!
# Excluding an adjoint highest weight

In the adjoint representation a highest-root lowering is the
corresponding Cartan element. Pairing the weighted operator acting
on it with a perpendicular Cartan element gives a sum of squares.
Any positive-grade root on which the latter element is nonzero
makes the sum strictly positive, contradicting the eigenline.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped ComplexOrder

namespace Kpz.Yangian.RootBasis

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {I J : Type*} [Fintype I] [Fintype J] {R : RootBasis V I J}
    {v : One d} {θ : J} {w s : I → ℝ}

lemma values_sub_smul (R : RootBasis V I J) (s w : I → ℝ) (r : ℝ) (i : J) :
    R.values (s - r • w) i = R.values s i - r * R.values w i := by
  simp only [values, Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_mul,mul_assoc,
    Finset.sum_sub_distrib,Finset.mul_sum]

lemma Grading.perpendicular (hg : R.Grading θ (R.values w))
    {i j : J} (hij : R.N i j θ ≠ 0) (hs : R.values s i ≠ R.values s j) :
    ∃ u, R.values u θ = 0 ∧ R.values u i ≠ 0 := by
  have he : R.values s θ = R.values s i + R.values s j := by
    simp only [values,fun a => R.additive a i j θ hij,mul_add,Finset.sum_add_distrib]
  refine ⟨s - (R.values s θ / 2) • w, ?_, ?_⟩
  · rw [R.values_sub_smul,hg.two]
    ring
  rw [R.values_sub_smul,(hg.split hij).1]
  intro h
  exact hs (by linarith)

lemma trace_coroot (R : RootBasis V I J) (u : I → ℝ) (i : J) :
    ntr (R.linearH u * adM (R.E i) (R.F i)) =
      (R.values u i : ℂ) * ntr (R.F i * R.E i) := by
  rw [← ntr_ad_swap,R.linearH_eig,smul_mul_assoc,ntr_smul,ntr_mul_comm]

lemma coroot_formula (R : RootBasis V I J) (i : J) :
    (V.cT : ℂ) • adM (R.E i) (R.F i) =
    ntr (R.F i * R.E i) • R.linearH (fun a => R.w a i) := by
  have ha : adM (R.E i) (R.F i) ∈ lieImage V :=
    lieImage_ad (R.root i) (lieImage_star (R.root i))
  have he (a : I) : adM (R.H a) (adM (R.E i) (R.F i)) = 0 := by
    rw [ad_derivation,R.eig,R.eig_lower,ad_smul_left,map_smul,neg_smul,add_neg_cancel]
  rw [R.cartan_projection ha he,linearH,Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← ntr_ad_swap,R.eig,smul_mul_assoc,ntr_smul,ntr_mul_comm,smul_smul,mul_comm]

lemma F_mem (R : RootBasis V I J) (i : J) : R.F i ∈ lieImage V :=
  lieImage_star (R.root i)

/-- The adjoint action on a particular column of the representation.
The two requirements specify the intertwining map and its normalization
on the highest vector. -/
structure Adjoint (R : RootBasis V I J) (v : One d) (θ : J) where
  L : One d →ₗ[ℂ] One d
  action : ∀ X ∈ lieImage V, ∀ M, L (X * M) = adM X (L M)
  highest : L v = R.E θ
  nonzero : R.E θ ≠ 0

namespace Adjoint

variable (D : R.Adjoint v θ)

theorem lower : D.L (R.F θ * v) = -adM (R.E θ) (R.F θ) := by
  rw [D.action _ (R.F_mem θ),D.highest,ad_skew]

lemma lower_smul (hV : V.cT ≠ 0) {r : ℝ} (hr : r ≠ 0)
    (hw : ∀ a, w a = r * R.w a θ) :
    ∃ c : ℂ, c ≠ 0 ∧ D.L (R.F θ * v) = c • R.linearH w := by
  have hz : ntr (R.F θ * R.E θ) ≠ 0 := by
    intro hz
    have hp := re_ntr_conjTranspose_mul_self_pos _ D.nonzero
    rw [RootBrackets.F] at hz
    rw [hz] at hp
    simp at hp
  have hc : (V.cT : ℂ) ≠ 0 := by exact_mod_cast hV
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have he : R.linearH w = (r : ℂ) • R.linearH (fun a => R.w a θ) := by
    simp only [linearH,hw,Complex.ofReal_mul,Finset.smul_sum,smul_smul]
  refine ⟨-((V.cT : ℂ)⁻¹ * ntr (R.F θ * R.E θ) * (r : ℂ)⁻¹),
    neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (inv_ne_zero hc) hz) (inv_ne_zero hr')), ?_⟩
  rw [D.lower,he,neg_smul,← smul_smul,inv_smul_smul₀ hr',← smul_smul,
    ← R.coroot_formula, inv_smul_smul₀ hc]

def weightedCoroots (R : RootBasis V I J) (w u : I → ℝ) : One d :=
  ∑ i, ((R.values u i : ℂ) * R.values w i) • adM (R.E i) (R.F i)

theorem apply_K {c : ℂ} (hc : D.L (R.F θ * v) = c • R.linearH w) (u : I → ℝ) :
    D.L (R.K (R.values u) * (R.F θ * v)) = c • weightedCoroots R w u := by
  rw [RootBrackets.K,RootBrackets.weighted,Finset.sum_mul,map_sum,weightedCoroots,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc,map_smul,RootBrackets.block,mul_assoc,D.action _ (R.F_mem i),
    D.action _ (R.root i),hc,map_smul,ad_skew (R.E i),R.linearH_eig,map_smul,map_neg,
    map_smul,ad_skew (R.F i)]
  simp only [smul_neg,neg_neg]
  rw [smul_comm (R.values u i : ℂ) c,smul_smul (R.values u i : ℂ)]

lemma pairing (R : RootBasis V I J) (w u : I → ℝ) :
    (ntr (R.linearH u * weightedCoroots R w u)).re =
    ∑ i, (R.values u i)^2 * R.values w i * (ntr (R.F i * R.E i)).re := by
  rw [weightedCoroots,Finset.mul_sum,ntr_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm,ntr_smul,R.trace_coroot]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem positive (hg : R.Grading θ (R.values w)) {u : I → ℝ} {i : J}
    (hi : R.E i ≠ 0) (hp : 0 < R.values w i) (hu : R.values u i ≠ 0) :
    0 < (ntr (R.linearH u * weightedCoroots R w u)).re := by
  rw [pairing]
  apply Finset.sum_pos'
  · intro j _
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (hg.bound j).1)
      (re_ntr_conjTranspose_mul_self_nonneg _)
  · exact ⟨i,Finset.mem_univ _,mul_pos (mul_pos (sq_pos_of_ne_zero hu) hp)
      (re_ntr_conjTranspose_mul_self_pos _ hi)⟩

include D in
theorem not_commuting (hv : R.Highest v) (hg : R.Grading θ (R.values w))
    (hV : V.cT ≠ 0) {r : ℝ} (hr : r ≠ 0) (hw : ∀ a, w a = r * R.w a θ)
    {i j : J} (hi : R.E i ≠ 0) (hij : R.N i j θ ≠ 0)
    (hs : R.values s i ≠ R.values s j) : ¬ R.Commuting := by
  intro hk
  obtain ⟨u,hθ,hu⟩ := hg.perpendicular hij hs
  obtain ⟨c,hc,hl⟩ := D.lower_smul hV hr hw
  obtain ⟨z,hz⟩ := Submodule.mem_span_singleton.mp (hv.eigenline hg hV (hk w u))
  have he := congrArg D.L hz
  rw [map_smul,D.apply_K hl,D.lower] at he
  have hh := congrArg (fun X => ntr (R.linearH u * X)) he
  rw [smul_neg,← neg_smul,mul_smul_comm,ntr_smul,R.trace_coroot,hθ,Complex.ofReal_zero,
    zero_mul,mul_zero,mul_smul_comm,ntr_smul] at hh
  have hz' := (mul_eq_zero.mp hh.symm).resolve_left hc
  have hp := positive hg hi (by rw [(hg.split hij).1]; norm_num) hu
  rw [hz'] at hp
  simp at hp

end Adjoint

end Kpz.Yangian.RootBasis
