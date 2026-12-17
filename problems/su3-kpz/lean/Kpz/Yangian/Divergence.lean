import Kpz.Yangian.Flux

/-!
# The only divergence is the spin difference

Project the identity ∑ Δₐ contrast(Bₐ) = 0 onto a spin in its second
leg and onto the traceless space in its first. It follows that every
Bₐ is itself a spin. The matrix of coefficients intertwines the adjoint
representation, hence is a real scalar by Schur's lemma.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped Kronecker

namespace Kpz.Yangian

variable {N d : ℕ} {G : LieAlg N} (V : Rep G (Fin d)) (h : Two d)

def centered : Module.End ℂ (One d) where
  toFun M := M - ntr M • 1
  map_add' := fun M L => by rw [ntr_add, add_smul]; abel
  map_smul' := fun z M => by rw [ntr_smul, smul_sub, smul_smul, RingHom.id_apply]

lemma centered_apply (M : One d) : centered M = M - ntr M • 1 := rfl

lemma centered_one [NeZero d] : centered (1 : One d) = 0 := by
  rw [centered_apply, ntr_one, one_smul, sub_self]

lemma centered_traceless {M : One d} (hM : ntr M = 0) : centered M = M := by
  rw [centered_apply, hM, zero_smul, sub_zero]

def spinProject (a : Fin N) : Two d →ₗ[ℂ] One d :=
  centered.comp (trRL.comp (LinearMap.mulLeft ℂ ((1 : One d) ⊗ₖ V.T a)))

lemma spinProject_kron (a : Fin N) (A B : One d) :
    spinProject V a (A ⊗ₖ B) = ntr (V.T a * B) • centered A := by
  change centered (trR (((1 : One d) ⊗ₖ V.T a) * (A ⊗ₖ B))) = _
  rw [← mul_kronecker_mul, one_mul, trR_kron, map_smul]

lemma spinProject_contrast [NeZero d] (a b : Fin N) (B : One d) (hB : ntr B = 0) :
    spinProject V a (total (V.T b) * contrast B) =
      (if a = b then (V.cT : ℂ) else 0) • B - ntr (V.T a * B) • V.T b := by
  simp only [total_apply, contrast_apply, add_mul, mul_sub, ← mul_kronecker_mul,
    one_mul, mul_one, map_add, map_sub, spinProject_kron, V.ntr_T, V.trace_orth,
    centered_one, centered_traceless (V.ntr_T b), centered_traceless hB, smul_zero,
    zero_smul]
  abel

def fluxCoeff : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun a b => (ntr (V.T a * flux V h (V.T b))).re

variable {V h}

lemma fluxCoeff_real (hh : hᴴ = h) (a b : Fin N) :
    (fluxCoeff V h a b : ℂ) = ntr (V.T a * flux V h (V.T b)) := by
  have he : star (ntr (V.T a * flux V h (V.T b))) = ntr (V.T a * flux V h (V.T b)) := by
    rw [← ntr_conjTranspose, conjTranspose_mul, flux_herm hh, V.herm, ntr_mul_comm]
  apply Complex.ext
  · rfl
  · have he' := congrArg Complex.im he
    rw [Complex.star_def, Complex.conj_im] at he'
    rw [Complex.ofReal_im]
    linarith

lemma Invariant.flux_linear [NeZero d] (hi : Invariant V h) (hh : hᴴ = h)
    (hD : ∀ a, defect V h (V.T a) = 0) (a : Fin N) :
    (V.cT : ℂ) • flux V h (V.T a) = ∑ b, (fluxCoeff V h a b : ℂ) • V.T b := by
  have he := congrArg (spinProject V a) (hi.source_sum hD)
  simp only [map_sum, map_zero, spinProject_contrast _ _ _ _ (flux_traceless V h _),
    ite_smul, zero_smul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, sub_eq_zero] at he
  simp only [fluxCoeff_real hh]
  exact he

lemma Invariant.flux_intertwines (hi : Invariant V h) (a : Fin N) :
    fluxCoeff V h * fr G a = fr G a * fluxCoeff V h := by
  ext i j
  have he : ntr (V.T i * flux V h (adM (V.T a) (V.T j))) =
      -ntr (adM (V.T a) (V.T i) * flux V h (V.T j)) := by
    rw [hi.flux_ad, ntr_ad, neg_neg]
  simp only [ad_apply, V.comm, map_smul, map_sum, mul_smul_comm, smul_mul_assoc,
    Finset.mul_sum, Finset.sum_mul, ntr_sum, ntr_smul] at he
  have him := congrArg Complex.im he
  simp only [Complex.neg_im, Complex.im_sum, Complex.I_mul_im, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at him
  rw [← Finset.sum_neg_distrib] at him
  simp only [Matrix.mul_apply, fluxCoeff, fr, Matrix.of_apply]
  refine Eq.trans (Finset.sum_congr rfl (fun k _ => mul_comm _ _)) (him.trans ?_)
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← neg_mul, G.f_anti23 a i k, neg_neg]

theorem Invariant.flux_scalar [NeZero d] (hi : Invariant V h)
    (hV : V.cT ≠ 0) (hh : hᴴ = h) (hD : ∀ a, defect V h (V.T a) = 0) :
    ∃ σ : ℝ, ∀ a, flux V h (V.T a) = (σ : ℂ) • V.T a := by
  obtain ⟨c,hc⟩ := real_schur hi.flux_intertwines
  refine ⟨c / V.cT, fun a => ?_⟩
  have he := hi.flux_linear hh hD a
  rw [hc] at he
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    apply_ite Complex.ofReal, Complex.ofReal_zero, ite_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at he
  have hv : (V.cT : ℂ) ≠ 0 := by exact_mod_cast hV
  apply smul_right_injective _ hv
  dsimp only
  rw [he, smul_smul, Complex.ofReal_div, mul_div_cancel₀ _ hv]

theorem Invariant.tests_of_defect [NeZero d] (hi : Invariant V h)
    (hV : V.cT ≠ 0) (hh : hᴴ = h) (hn : ∀ z : ℂ, h ≠ z • 1)
    {y : Fin N → ℝ} (hy : y ≠ 0) (hD : defect V h (V.act y) = 0) :
    ∃ σ : ℝ, σ ≠ 0 ∧ ∀ a, Test V h σ (V.T a) := by
  have hd := hi.defect_all hy hD
  obtain ⟨σ,hσ⟩ := hi.flux_scalar hV hh hd
  have ht (a : Fin N) : Test V h σ (V.T a) := by
    have he := hd a
    rw [defect_apply, sub_eq_zero, hσ, map_smul] at he
    exact he
  refine ⟨σ, fun he => ?_, ht⟩
  subst σ
  apply (hi.scalar_of_comm_oriented (fun a => ?_)).elim hn
  have ha := ht a
  unfold Test at ha
  rw [Complex.ofReal_zero, zero_smul] at ha
  exact ha

lemma Test.defect_zero [NeZero d] {σ : ℝ} {M : One d} (ht : Test V h σ M)
    (hm : ntr M = 0) : defect V h M = 0 := by
  have he : source V h M = (σ : ℂ) • contrast M := ht
  rw [defect_apply, flux_apply, he, trR_smul, map_smul, contrast_apply, trR_sub,
    trR_kron_one, trR_kron, hm, zero_smul, sub_zero, contrast_apply, sub_self]

theorem Invariant.defect_iff [NeZero d] (hi : Invariant V h)
    (hV : V.cT ≠ 0) (hh : hᴴ = h) (hn : ∀ z : ℂ, h ≠ z • 1)
    {y : Fin N → ℝ} (hy : y ≠ 0) :
    defect V h (V.act y) = 0 ↔ ∃ σ : ℝ, σ ≠ 0 ∧ ∀ v, Test V h σ (V.act v) := by
  refine ⟨fun hD => ?_, fun ⟨_,_,ht⟩ => (ht y).defect_zero (V.ntr_act _)⟩
  obtain ⟨σ,hσ,ht⟩ := hi.tests_of_defect hV hh hn hy hD
  refine ⟨σ,hσ,fun v => ?_⟩
  change source V h (V.act v) = (σ : ℂ) • contrast (V.act v)
  have he (a : Fin N) : source V h (V.T a) = (σ : ℂ) • contrast (V.T a) := ht a
  simp only [Rep.act, map_sum, map_smul, he, Finset.smul_sum, smul_smul, mul_comm]

end Kpz.Yangian
