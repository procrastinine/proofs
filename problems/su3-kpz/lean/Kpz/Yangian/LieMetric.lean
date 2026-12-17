import Kpz.Yangian.OpenChain
import Kpz.Yangian.Symmetry
import Kpz.LaxFamily.Fresh

/-!
# Trace pairings for the on-site symmetry algebra

The normalized trace is used bilinearly in the algebraic identities.
Taking a conjugate transpose in one argument at the final step gives a
positive quadratic form. In particular the commutator with the spin
coupling is a scaled isometry on the represented Lie algebra.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped Kronecker

namespace Kpz.Yangian

section Trace

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma ntr_ad (A B C : Matrix ι ι ℂ) :
    ntr (adM A B * C) = -ntr (B * adM A C) := by
  rw [ad_apply, ad_apply, sub_mul, mul_sub, ntr_sub, ntr_sub, neg_sub, mul_assoc,
    mul_assoc, ntr_mul_comm A, mul_assoc]

lemma ntr_ad_swap (A B C : Matrix ι ι ℂ) :
    ntr (adM A B * C) = ntr (A * adM B C) := by
  rw [ad_apply, ad_apply, sub_mul, mul_sub, ntr_sub, ntr_sub, mul_assoc, mul_assoc,
    ntr_mul_comm B, mul_assoc]

omit [DecidableEq ι] [DecidableEq κ] in
lemma ntr_kronecker (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    ntr (A ⊗ₖ B) = ntr A * ntr B := by
  simp only [ntr, Fintype.card_prod, Nat.cast_mul, mul_inv, trace_kronecker]
  ring

omit [DecidableEq ι] [DecidableEq κ] in
lemma ntr_pair (A B : Matrix ι ι ℂ) (C D : Matrix κ κ ℂ) :
    ntr ((A ⊗ₖ C) * (B ⊗ₖ D)) = ntr (A * B) * ntr (C * D) := by
  rw [← mul_kronecker_mul, ntr_kronecker]

lemma ad_bracket (A B C : Matrix ι ι ℂ) :
    adM (adM A B) C = adM A (adM B C) - adM B (adM A C) := by
  simp only [ad_apply]
  noncomm_ring

lemma commute_ad {A B C : Matrix ι ι ℂ}
    (hb : A * B = B * A) (hc : A * C = C * A) :
    A * adM B C = adM B C * A := by
  rw [← sub_eq_zero, ← ad_apply, ad_comm hb, ad_eq_zero hc, map_zero]

lemma ad_skew (A B : Matrix ι ι ℂ) : adM A B = -adM B A := by
  rw [ad_apply, ad_apply, neg_sub]

end Trace

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

/-- Simultaneous action of one on-site generator on both sites. -/
def total : One d →ₗ[ℂ] Two d where
  toFun L := L ⊗ₖ 1 + 1 ⊗ₖ L
  map_add' L M := by rw [add_kronecker, kronecker_add]; abel
  map_smul' c L := by rw [smul_kronecker, kronecker_smul, smul_add, RingHom.id_apply]

/-- Antisymmetric difference of the single-site actions. -/
def contrast : One d →ₗ[ℂ] Two d where
  toFun L := L ⊗ₖ 1 - 1 ⊗ₖ L
  map_add' L M := by rw [add_kronecker, kronecker_add]; abel
  map_smul' c L := by rw [smul_kronecker, kronecker_smul, smul_sub, RingHom.id_apply]

/-- The oriented pair, in the commutator convention without the phase -i. -/
def oriented (V : Rep G (Fin d)) : One d →ₗ[ℂ] Two d where
  toFun L := adM (coupling V) (L ⊗ₖ 1)
  map_add' L M := by rw [add_kronecker, map_add]
  map_smul' c L := by rw [smul_kronecker, map_smul, RingHom.id_apply]

lemma total_apply (L : One d) : total L = L ⊗ₖ 1 + 1 ⊗ₖ L := rfl
lemma contrast_apply (L : One d) : contrast L = L ⊗ₖ 1 - 1 ⊗ₖ L := rfl
lemma oriented_apply (V : Rep G (Fin d)) (L : One d) :
    oriented V L = adM (coupling V) (L ⊗ₖ 1) := rfl

lemma ad_total (L M : One d) : adM (total L) (total M) = total (adM L M) := by
  rw [total_apply, total_apply, total_apply, map_add, ad_left, ad_right]

lemma ad_contrast (L M : One d) : adM (total L) (contrast M) = contrast (adM L M) := by
  rw [total_apply, contrast_apply, contrast_apply, map_sub, ad_left, ad_right]

lemma ad_oriented (V : Rep G (Fin d)) (a : Fin N) (M : One d) :
    adM (total (V.T a)) (oriented V M) = oriented V (adM (V.T a) M) := by
  rw [total_apply, oriented_apply, oriented_apply, ad_comm (coupling_invariant V a).symm,
    ad_left]

/-- All continuous on-site symmetries, with complex coefficients allowed. -/
def OnSite (h : Two d) (M : One d) : Prop := h * total M = total M * h

variable {h : Two d} {L M : One d}

lemma Invariant.onSite (hi : Invariant V h) (a : Fin N) : OnSite h (V.T a) := hi a

lemma Invariant.onSite_lc (hi : Invariant V h) (v : Fin N → ℂ) : OnSite h (V.lc v) := by
  rw [OnSite, Rep.lc_apply, map_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, mul_smul_comm, smul_mul_assoc, total_apply, hi a]

lemma OnSite.sub (hl : OnSite h L) (hm : OnSite h M) : OnSite h (L-M) := by
  unfold OnSite at *
  rw [map_sub, mul_sub, sub_mul, hl, hm]

lemma OnSite.bracket (hl : OnSite h L) (hm : OnSite h M) : OnSite h (adM L M) := by
  rw [OnSite, ← ad_total]
  exact commute_ad hl hm

lemma OnSite.star (hh : hᴴ = h) (hl : OnSite h L) : OnSite h Lᴴ := by
  have hg := congrArg Matrix.conjTranspose hl
  simp only [total_apply, conjTranspose_mul, conjTranspose_add, conjTranspose_kronecker,
    hh, conjTranspose_one] at hg
  exact hg.symm

/-- Trace orthogonality to all Lie generators. -/
def OrthLie (V : Rep G (Fin d)) (L : One d) : Prop := ∀ a, ntr (V.T a * L) = 0

lemma OrthLie.star (hl : OrthLie V L) : OrthLie V Lᴴ := by
  intro a
  have ht := ntr_conjTranspose (V.T a * L)
  rw [conjTranspose_mul, V.herm, hl, star_zero, ntr_mul_comm] at ht
  exact ht

lemma OrthLie.lc (hl : OrthLie V L) (v : Fin N → ℂ) : ntr (V.lc v * L) = 0 := by
  unfold OrthLie at hl
  simp only [Rep.lc_apply, Finset.sum_mul, ntr_sum, smul_mul_assoc, ntr_smul, hl,
    mul_zero, Finset.sum_const_zero]

lemma OrthLie.ad (hl : OrthLie V L) (a : Fin N) : OrthLie V (adM L (V.T a)) := by
  intro b
  rw [ntr_mul_comm, ntr_ad_swap, ntr_mul_comm, ad_apply, V.comm_eq_lc, hl.lc]

lemma OrthLie.comm (hl : OrthLie V L) (a b : Fin N) :
    ntr (adM (V.T a) (V.T b) * L) = 0 := by
  rw [ad_apply, V.comm_eq_lc, hl.lc]

/-- Orthogonal projection onto the complexified spin image. -/
lemma orth_decomposition (V : Rep G (Fin d)) (hV : V.cT ≠ 0) (M : One d) :
    ∃ v, OrthLie V (M - V.lc v) := by
  let v := fun a => ntr (V.T a * M) / (V.cT : ℂ)
  have hc : (V.cT : ℂ) ≠ 0 := by exact_mod_cast hV
  refine ⟨v, fun a => ?_⟩
  rw [mul_sub, ntr_sub, Rep.lc_apply, Finset.mul_sum, ntr_sum]
  simp only [mul_smul_comm, ntr_smul, V.trace_orth, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, v, div_mul_cancel₀ _ hc, sub_self]

/-- The contraction constant for the oriented pair. -/
def adjScale (V : Rep G (Fin d)) : ℂ := G.Cadj * (V.cT : ℂ)

lemma ad_metric (V : Rep G (Fin d)) (a : Fin N) (M : One d) :
    ∑ b, ntr (adM (V.T b) (V.T a) * adM (V.T b) M) =
      -(G.Cadj : ℂ) * ntr (V.T a * M) := by
  have he : ∑ b, adM (V.T b) (adM (V.T b) (V.T a)) = (G.Cadj : ℂ) • V.T a :=
    V.cas_T a
  rw [← neg_inj, ← Finset.sum_neg_distrib]
  simp_rw [← ntr_ad, ← ntr_sum, ← Finset.sum_mul, he, smul_mul_assoc, ntr_smul]
  ring

theorem oriented_metric (V : Rep G (Fin d)) (a : Fin N) (M : One d) :
    ntr (oriented V (V.T a) * oriented V M) =
      -adjScale V * ntr (V.T a * M) := by
  rw [oriented_apply, oriented_apply, coupling_ad, coupling_ad, Finset.sum_mul, ntr_sum]
  simp only [Finset.mul_sum, ntr_sum, ntr_pair, V.trace_orth, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [← Finset.sum_mul, ad_metric, adjScale]
  ring

end Kpz.Yangian
