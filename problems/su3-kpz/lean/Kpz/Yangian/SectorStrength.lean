import Kpz.Yangian.PairSpectrum
import Kpz.Yangian.RootSpan

/-!
# A nonzero spin transition acts on every source vector

Consider two inequivalent sectors in a tensor product. A nonzero
spin transition between them cannot vanish on a chosen vector of
the source for every spin component. Indeed, summing the squares of
its components gives a positive invariant operator, hence a nonzero
scalar on the irreducible source. This allows one to read selection
rules from a highest vector.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped Kronecker

namespace Kpz.Yangian.PairSpectrum

variable {N : ℕ} {G : LieAlg N}
  {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] {A : Rep G ι} {B : Rep G κ}
  {J : Type*} [Fintype J] (S : PairSpectrum A B J)

/-- Schur's scalar-commutant criterion within each sector. -/
def Irreducible : Prop :=
  ∀ k M, S.P k * M = M → M * S.P k = M →
    (∀ a, Commute M (siteL A a + siteR B a)) → ∃ z : ℂ, M = z • S.P k

/-- The transition induced by an operator on the first site. -/
def transition (j k : J) : Mat ι →ₗ[ℂ] PairM ι κ where
  toFun X := S.P j * (X ⊗ₖ 1) * S.P k
  map_add' X Y := by rw [add_kronecker, mul_add, add_mul]
  map_smul' z X := by simp only [smul_kronecker, mul_smul_comm, smul_mul_assoc,
    RingHom.id_apply]

lemma transition_apply (j k : J) (X : Mat ι) :
    S.transition j k X = S.P j * (X ⊗ₖ 1) * S.P k := rfl

lemma transition_herm (j k : J) (a : Fin N) :
    (S.transition j k (A.T a))ᴴ = S.transition k j (A.T a) := by
  simp only [transition_apply, conjTranspose_mul, conjTranspose_kronecker,
    conjTranspose_one, A.herm, S.herm, mul_assoc]

lemma transition_nonzero {j k : J} (h : S.graph.Adj j k) :
    ∃ a, S.transition j k (A.T a) ≠ 0 := by
  obtain ⟨hk,a,ha⟩ := h
  have hs : S.P j * (siteL A a + siteR B a) * S.P k = 0 := by
    rw [(S.inv j a).eq, mul_assoc, S.orth j k hk, mul_zero]
  refine ⟨a, fun he => ha ?_⟩
  change S.P j * siteL A a * S.P k = 0 at he
  rw [mul_add, add_mul, he, zero_add] at hs
  rw [pairY, mul_sub, sub_mul, he, hs, sub_zero]

lemma ad_transition (j k : J) (a : Fin N) (X : Mat ι) :
    adM (siteL A a + siteR B a) (S.transition j k X) =
    S.transition j k (adM (A.T a) X) := by
  rw [transition_apply, transition_apply, ad_mul, ad_mul,
    ad_eq_zero (S.inv j a).symm.eq, ad_eq_zero (S.inv k a).symm.eq, zero_mul,
    zero_add, mul_zero, add_zero]
  suffices adM (siteL A a + siteR B a) (X ⊗ₖ 1) = adM (A.T a) X ⊗ₖ (1 : Mat κ) by
    rw [this]
  simp only [siteL, siteR, ad_apply, add_mul, mul_add, ← mul_kronecker_mul,
    one_mul, mul_one, sub_kron]
  abel

def strength (j k : J) : PairM ι κ :=
  ∑ a, S.transition k j (A.T a) * S.transition j k (A.T a)

lemma strength_inv (j k : J) (a : Fin N) :
    Commute (S.strength j k) (siteL A a + siteR B a) := by
  apply Commute.symm
  show _ * _ = _ * _
  rw [← sub_eq_zero, ← ad_apply, strength, map_sum]
  simp only [ad_mul, S.ad_transition]
  simp only [ad_apply, A.comm, map_sum, map_smul, smul_mul_assoc,
    mul_smul_comm, Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib,
    smul_sum, smul_smul]
  exact antisymm_contraction (G := G) a
    (fun b c => S.transition k j (A.T b) * S.transition j k (A.T c))

lemma strength_pos {j k : J} (h : S.graph.Adj j k) :
    0 < (ntr (S.strength j k)).re := by
  obtain ⟨a,ha⟩ := S.transition_nonzero h
  rw [strength, ntr_sum, Complex.re_sum]
  simp_rw [← S.transition_herm j k]
  exact Finset.sum_pos' (fun _ _ => re_ntr_conjTranspose_mul_self_nonneg _)
    ⟨a, mem_univ a, re_ntr_conjTranspose_mul_self_pos _ ha⟩

theorem strength_scalar (hs : S.Irreducible) {j k : J} (h : S.graph.Adj j k) :
    ∃ z : ℂ, z ≠ 0 ∧ S.strength j k = z • S.P k := by
  have hl : S.P k * S.strength j k = S.strength j k := by
    simp only [strength, Finset.mul_sum, transition_apply, ← mul_assoc, S.idem]
  have hr : S.strength j k * S.P k = S.strength j k := by
    simp only [strength, Finset.sum_mul, transition_apply, mul_assoc, S.idem]
  obtain ⟨z,hz⟩ := hs k _ hl hr (S.strength_inv j k)
  refine ⟨z, fun he => ?_, hz⟩
  have hp := S.strength_pos h
  simp [hz, he, ntr_eq_zero_of_trace _ (trace_zero _ _)] at hp

theorem transition_on_vector (hs : S.Irreducible) {j k : J} (h : S.graph.Adj j k)
    {X : PairM ι κ} (hk : S.P k * X = X) (hx : X ≠ 0) :
    ∃ a, S.P j * (A.T a ⊗ₖ 1) * X ≠ 0 := by
  obtain ⟨z,hz,he⟩ := S.strength_scalar hs h
  by_contra! hall
  have hzero (a : Fin N) : S.transition j k (A.T a) * X = 0 := by
    rw [transition_apply, mul_assoc _ (S.P k), hk, hall]
  have he' := congrArg (fun M => M * X) he
  simp only [strength, Finset.sum_mul, mul_assoc, hzero, mul_zero, Finset.sum_const_zero,
    smul_mul_assoc, hk] at he'
  exact (smul_ne_zero hz hx) he'.symm

end Kpz.Yangian.PairSpectrum
