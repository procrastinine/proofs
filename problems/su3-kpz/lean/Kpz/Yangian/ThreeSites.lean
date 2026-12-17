import Kpz.Yangian.OpenChain
import Kpz.LaxFamily.PermLax

/-!
# Extracting physical spin equations from an auxiliary space

Tensoring with the auxiliary generators is an injective map on lists of
operators if the auxiliary trace constant is nonzero. The commutator
of two overlapping couplings is the image under this map of the
oriented pair on the physical sites.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped Kronecker

namespace Kpz.Yangian

variable {N d : ℕ} {G : LieAlg N}
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Contract an auxiliary generator with every term in a list. -/
def auxSum (A : Rep G ι) (M : Fin N → Matrix κ κ ℂ) := ∑ a, A.T a ⊗ₖ M a

lemma auxSum_sub (A : Rep G ι) (M L : Fin N → Matrix κ κ ℂ) :
    auxSum A (fun a => M a - L a) = auxSum A M - auxSum A L := by
  simp only [auxSum, kron_sub, Finset.sum_sub_distrib]

omit [Fintype κ] [DecidableEq κ] in
lemma auxSum_smul (A : Rep G ι) (c : ℂ) (M : Fin N → Matrix κ κ ℂ) :
    auxSum A (fun a => c • M a) = c • auxSum A M := by
  simp only [auxSum, kronecker_smul, Finset.smul_sum]

lemma auxSum_ad (A : Rep G ι) (h : Matrix κ κ ℂ) (M : Fin N → Matrix κ κ ℂ) :
    adM ((1 : Matrix ι ι ℂ) ⊗ₖ h) (auxSum A M) = auxSum A (fun a => adM h (M a)) := by
  simp only [ad_apply, auxSum, Finset.mul_sum, Finset.sum_mul, ← mul_kronecker_mul,
    one_mul, mul_one, kron_sub, Finset.sum_sub_distrib]

lemma auxSum_component (A : Rep G ι) (M : Fin N → Matrix κ κ ℂ) (b : Fin N) :
    trL ((A.T b ⊗ₖ (1 : Matrix κ κ ℂ)) * auxSum A M) = (A.cT : ℂ) • M b := by
  unfold auxSum
  rw [Finset.mul_sum, show ∀ X : Fin N → Matrix (ι × κ) (ι × κ) ℂ,
    trL (∑ a, X a) = ∑ a, trL (X a) from fun X => map_sum trLL X _]
  simp only [← mul_kronecker_mul, one_mul, trL_kron, A.trace_orth, ite_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

theorem auxSum_injective {A : Rep G ι} (ha : A.cT ≠ 0) :
    Function.Injective (auxSum (κ := κ) A) := by
  intro M L h
  funext b
  have hne : (A.cT : ℂ) ≠ 0 := by exact_mod_cast ha
  apply smul_right_injective _ hne
  change (A.cT : ℂ) • M b = (A.cT : ℂ) • L b
  rw [← auxSum_component A M b, h, auxSum_component]

omit [Fintype ι] [DecidableEq ι] in
lemma emb_left_kron (B : Matrix ι ι ℂ) (D : One d) :
    emb12 (κ' := Fin d) (B ⊗ₖ D) = B ⊗ₖ (D ⊗ₖ (1 : One d)) := by
  ext ⟨a,x,y⟩ ⟨a',x',y'⟩
  simp only [emb12_apply, kronecker_apply, Matrix.one_apply, mul_assoc]

omit [Fintype ι] [DecidableEq ι] in
lemma emb_right_kron (B : Matrix ι ι ℂ) (D : One d) :
    emb13 (κ := Fin d) (B ⊗ₖ D) = B ⊗ₖ ((1 : One d) ⊗ₖ D) := by
  ext ⟨a,x,y⟩ ⟨a',x',y'⟩
  simp only [emb13_apply, kronecker_apply, Matrix.one_apply]
  ring

omit [Fintype ι] in
lemma emb_bond (h : Two d) : emb23 (ι := ι) h = (1 : Matrix ι ι ℂ) ⊗ₖ h := by
  ext ⟨a,x,y⟩ ⟨a',x',y'⟩
  simp only [emb23_apply, kronecker_apply, Matrix.one_apply]

variable {S : Kpz.LaxFamily.Setting N d} (A : Rep S.𝔤 ι)

lemma aux_first :
    emb12 (κ' := Fin d) (Xof A) = auxSum A (fun a => S.V.T a ⊗ₖ (1 : One d)) := by
  change emb12Hom ι (Fin d) (Fin d) (∑ a, A.T a ⊗ₖ S.V.T a) = _
  simp only [map_sum, emb12Hom_apply, emb_left_kron, auxSum]

lemma aux_second :
    emb13 (κ := Fin d) (Xof A) = auxSum A (fun a => (1 : One d) ⊗ₖ S.V.T a) := by
  change emb13Hom ι (Fin d) (Fin d) (∑ a, A.T a ⊗ₖ S.V.T a) = _
  simp only [map_sum, emb13Hom_apply, emb_right_kron, auxSum]

lemma aux_comm_total :
    emb23 (ι := ι) S.h * (emb12 (Xof A) + emb13 (Xof A)) =
      (emb12 (Xof A) + emb13 (Xof A)) * emb23 S.h := by
  rw [emb_bond, aux_first, aux_second, auxSum, auxSum, ← Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← kronecker_add, ← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one, S.h_inv]

/-- The three-site identity uses only the Lie relations and invariance
of the metric. -/
theorem aux_pair :
    adM (emb12 (κ' := Fin d) (Xof A)) (emb13 (Xof A)) =
    auxSum A (fun a => adM (coupling S.V) (S.V.T a ⊗ₖ 1)) := by
  rw [aux_first, aux_second, ad_apply, auxSum, auxSum, auxSum]
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have pair (a : Fin N) :
      (A.T a ⊗ₖ (S.V.T a ⊗ₖ (1 : One d))) *
          (∑ b, A.T b ⊗ₖ ((1 : One d) ⊗ₖ S.V.T b)) -
        (∑ b, A.T b ⊗ₖ ((1 : One d) ⊗ₖ S.V.T b)) *
          (A.T a ⊗ₖ (S.V.T a ⊗ₖ (1 : One d))) =
      ∑ b, ∑ c, (Complex.I * (S.𝔤.f a b c : ℂ)) •
          (A.T c ⊗ₖ (S.V.T a ⊗ₖ S.V.T b)) := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [← mul_kronecker_mul, mul_one, one_mul]
    rw [← sub_kron, A.comm, smul_kronecker, sum_kron, smul_sum]
    simp only [smul_kronecker, smul_smul]
  simp_rw [pair]
  conv_rhs => simp only [coupling_ad]
  conv_rhs => simp only [ad_apply, S.V.comm, smul_kronecker, kronecker_smul,
    sum_kron, kron_sum, smul_sum, smul_smul]
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, b]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [S.𝔤.f_cyc a b c]

end Kpz.Yangian
