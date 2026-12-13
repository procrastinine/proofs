import Kpz.Profile.WaveCasimir

/-!
# Separating the auxiliary and site Casimirs

On tensor-product observables the auxiliary Casimir acts on the first
factor. The site Casimir is a multiple of the projection orthogonal to
the site identity. This makes its energy computable from one partial
trace.
-/
noncomputable section
open Matrix
open scoped Kronecker
namespace Kpz.Profile.Casimir

open Kpz.CurrentBound Kpz.LaxFamily
variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable {N d : ℕ} {S : Kpz.LaxFamily.Setting N d}

lemma weighted_pair (X : Matrix α α ℂ) (Y : Matrix (α × β) (α × β) ℂ) :
    pair (X ⊗ₖ 1) Y = (Fintype.card β:ℝ) * pair X (trR Y) := by
  unfold pair
  rw [conjTranspose_kronecker,conjTranspose_one,trace_kron_mul,
    ← Complex.ofReal_natCast,Complex.re_ofReal_mul]

lemma kron_pair [Nonempty β] (X Y : Matrix α α ℂ) :
    pair (X ⊗ₖ (1:Matrix β β ℂ)) (Y ⊗ₖ 1) = (Fintype.card β:ℝ)*pair X Y := by
  rw [weighted_pair,trR_kron_one]

lemma projection_pair (X : Matrix (α × β) (α × β) ℂ) :
    pair X (trR X ⊗ₖ 1) = (Fintype.card β:ℝ)*hn (trR X)^2 := by
  rw [pair_symm,weighted_pair,pair_self]

omit [Fintype α] [DecidableEq α] in
private lemma tensor_expansion (X : Matrix (α × β) (α × β) ℂ) :
    ∑ i, ∑ j, blkM X i j ⊗ₖ Matrix.single i j (1:ℂ) = X := by
  ext ⟨a,i⟩ ⟨b,j⟩
  simp only [Matrix.sum_apply,kronecker_apply,Matrix.single_apply,blkM,Matrix.of_apply,
    ite_and,mul_ite,mul_one,mul_zero]
  simp

omit [Fintype α] [DecidableEq α] in
lemma tensor_ext {E : Type*} [AddCommMonoid E] [Module ℂ E]
    {f g : Matrix (α × β) (α × β) ℂ →ₗ[ℂ] E}
    (h : ∀ X : Matrix α α ℂ, ∀ Y : Matrix β β ℂ, f (X ⊗ₖ Y) = g (X ⊗ₖ Y)) :
    f = g := by
  refine LinearMap.ext fun X => ?_
  rw [← tensor_expansion X]
  simp only [map_sum,h]

lemma ad_first (T X : Matrix α α ℂ) (Y : Matrix β β ℂ) :
    adM (T ⊗ₖ 1) (X ⊗ₖ Y) = adM T X ⊗ₖ Y := by
  simp only [adM_apply'',← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,sub_kron]

lemma ad_second (T Y : Matrix β β ℂ) (X : Matrix α α ℂ) :
    adM (1 ⊗ₖ T) (X ⊗ₖ Y) = X ⊗ₖ adM T Y := by
  simp only [adM_apply'',← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,kron_sub]

def operator (T : Fin N → Matrix α α ℂ) : Module.End ℂ (Matrix α α ℂ) :=
  ∑ a, adM (T a) ∘ₗ adM (T a)

lemma operator_apply (T : Fin N → Matrix α α ℂ) (X : Matrix α α ℂ) :
    operator T X = ∑ a, adM (T a) (adM (T a) X) := by
  simp only [operator,LinearMap.sum_apply,LinearMap.comp_apply]

lemma operator_energy (T : Fin N → Matrix α α ℂ) (ht : ∀ i, (T i)ᴴ = T i)
    (X : Matrix α α ℂ) :
    pair X (operator T X) = ∑ i, hn (adM (T i) X)^2 := by
  rw [operator_apply,pair_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← pair_ad _ _ _ (ht i),pair_self]

variable (A : Rep S.𝔤 α)

lemma first_eq : operator (fun i => A.T i ⊗ₖ (1 : Matrix β β ℂ)) = liftLin A.casL := by
  apply tensor_ext
  intro X Y
  simp only [operator_apply,ad_first,liftLin_apply,liftL_kron,Rep.casL_apply,casimir_eq,sum_kron]

omit [Fintype β] in
lemma first_hermitian (i : Fin N) :
    (A.T i ⊗ₖ (1 : Matrix β β ℂ))ᴴ = A.T i ⊗ₖ 1 := by
  rw [conjTranspose_kronecker,A.herm,conjTranspose_one]

omit [Fintype α] in
lemma second_hermitian (i : Fin N) :
    ((1 : Matrix α α ℂ) ⊗ₖ S.V.T i)ᴴ = 1 ⊗ₖ S.V.T i := by
  rw [conjTranspose_kronecker,S.V.herm,conjTranspose_one]

lemma lifted_form (X : Matrix (α × β) (α × β) ℂ) :
    pair X (liftLin A.casL X) = ∑ i, hn (adM (A.T i ⊗ₖ 1) X)^2 := by
  rw [← first_eq]
  exact operator_energy _ (first_hermitian A) X

lemma lifted_symm (X Y : Matrix (α × β) (α × β) ℂ) :
    pair X (liftLin A.casL Y) = pair (liftLin A.casL X) Y := by
  rw [← first_eq,operator_apply,operator_apply,pair_sum,pair_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pair_ad _ _ _ (first_hermitian A i),pair_ad _ _ _ (first_hermitian A i)]

theorem fundamental_casimir (hS : IsDefiningSU S) (X : Matrix (Fin d) (Fin d) ℂ) :
    S.V.cas X = (d:ℂ) • (X - ntr X • 1) := by
  have hd : (d : ℂ) ≠ 0 := by have := S.two_le; exact_mod_cast (show d ≠ 0 by omega)
  have hh (b : Fin N) :
      adM (S.V.T b) (adM (S.V.T b) X) =
        S.V.T b * 1 * S.V.T b * X - (2:ℂ) • (S.V.T b * X * S.V.T b) +
        X * (S.V.T b * 1 * S.V.T b) := by
    simp only [adM_apply'',Matrix.mul_one,two_smul]
    noncomm_ring
  rw [casimir_eq]
  simp_rw [hh]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,
    ← Finset.smul_sum,hS.sum_mul_mul,hS.sum_mul_mul,trace_one,Fintype.card_fin]
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,
    smul_sub,smul_smul,sub_mul,mul_sub,ntr,Fintype.card_fin]
  match_scalars <;> field_simp
  ring

theorem second_eq (hS : IsDefiningSU S) (X : Matrix (α × Fin d) (α × Fin d) ℂ) :
    operator (fun i => 1 ⊗ₖ S.V.T i) X = (d:ℂ) • (X - trR X ⊗ₖ 1) := by
  have he (M : Matrix α α ℂ) (Y : Matrix (Fin d) (Fin d) ℂ) :
      operator (fun i => 1 ⊗ₖ S.V.T i) (M ⊗ₖ Y) =
        (d:ℂ) • (M ⊗ₖ Y - trR (M ⊗ₖ Y) ⊗ₖ 1) := by
    rw [operator_apply]
    simp only [ad_second,← kron_sum,← casimir_eq,fundamental_casimir hS,trR_kron,
      kronecker_smul,kron_sub,smul_kronecker]
  rw [← tensor_expansion X]
  simp only [map_sum,he,trR_sum,sum_kron,← Finset.smul_sum,Finset.sum_sub_distrib]

lemma site_energy (hS : IsDefiningSU S) (X : Matrix (α × Fin d) (α × Fin d) ℂ) :
    ∑ i, hn (adM (1 ⊗ₖ S.V.T i) X)^2 = (d:ℝ)*(hn X^2-d*hn (trR X)^2) := by
  rw [← operator_energy _ (second_hermitian (S := S)),second_eq hS,
    ← Complex.ofReal_natCast,pair_smul,pair_sub,pair_self,projection_pair,Fintype.card_fin]

end Kpz.Profile.Casimir
