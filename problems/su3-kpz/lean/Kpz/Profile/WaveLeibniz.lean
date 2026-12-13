import Kpz.Profile.WaveSite

/-!
# Testing the second moment with the one-site interaction

The contribution with two auxiliary derivatives can be separated by
Leibniz's rule. This avoids computing the transition probabilities for
adjacent diagrams. Only the total-generator commutation relation and
the quadratic identity for the interaction are needed.
-/
noncomputable section
open Matrix
open scoped Kronecker
namespace Kpz.Profile.Casimir

open Kpz.CurrentBound Kpz.LaxFamily
variable {α : Type} [Fintype α] [DecidableEq α]
variable {N d : ℕ} {S : Kpz.LaxFamily.Setting N d}

lemma operator_product (T : Fin N → Matrix α α ℂ) (X Y : Matrix α α ℂ) :
    operator T (X*Y) = operator T X * Y + X * operator T Y +
      (2:ℂ) • ∑ a, adM (T a) X * adM (T a) Y := by
  simp only [operator_apply,Matrix.mul_sum,Matrix.sum_mul,Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ad_leibniz,map_add,ad_leibniz,ad_leibniz,two_smul]
  abel

variable (A : Rep S.𝔤 α) (c₀ : ℝ)

def secondBracket (Y : Matrix α α ℂ) :=
  adM (Zof A 2 c₀) (adM (Zof A 2 c₀) (Y ⊗ₖ 1))

def remainder (Y : Matrix α α ℂ) :=
  (2:ℂ) • ∑ b, (1 ⊗ₖ S.V.T b) * adM (Zof A 2 c₀) (adM (A.T b) Y ⊗ₖ 1)

lemma lifted_Z :
    liftLin A.casL (Zof A 2 c₀) =
      (S.𝔤.Cadj:ℂ) • (Zof A 2 c₀ - (c₀:ℂ) • 1) := by
  have he : liftLin A.casL (1:Matrix (α × Fin d) (α × Fin d) ℂ) = 0 := by
    rw [← first_eq,operator_apply]
    simp only [adM_apply'',Matrix.one_mul,Matrix.mul_one,sub_self,Matrix.mul_zero,
      Matrix.zero_mul,Finset.sum_const_zero]
  rw [Zof_eq,add_sub_cancel_right,map_add,map_smul,map_smul,he,smul_zero,add_zero]
  unfold Xof
  rw [map_sum,smul_comm (S.𝔤.Cadj:ℂ),Finset.smul_sum]
  simp only [liftLin_apply,liftL_kron,Rep.casL_apply,Rep.cas_T,smul_kronecker,Finset.smul_sum]

lemma invariant_bracket (a : Fin N) :
    adM (A.T a ⊗ₖ 1) (Zof A 2 c₀) = adM (Zof A 2 c₀) (1 ⊗ₖ S.V.T a) := by
  have h := Zof_comm_of A 2 c₀ _ (Xof_comm_E A a)
  rw [Matrix.mul_add,Matrix.add_mul] at h
  rw [adM_apply'',adM_apply'']
  exact sub_eq_sub_iff_add_eq_add.mpr (by rw [← h,add_comm])

lemma first_bracket (Y : Matrix α α ℂ) :
    adM (Zof A 2 c₀) (Y ⊗ₖ 1) =
      (2:ℂ) • ∑ b, (1 ⊗ₖ S.V.T b)*(adM (A.T b) Y ⊗ₖ 1) := by
  rw [adM_apply'',Zof_comm,comm_Xof_kron_one,Complex.ofReal_ofNat]
  simp only [adM_apply'',← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

lemma second_bracket (Y : Matrix α α ℂ) :
    secondBracket A c₀ Y =
      (2:ℂ) • ∑ b, adM (A.T b ⊗ₖ 1) (Zof A 2 c₀) *
        adM (A.T b ⊗ₖ 1) (Y ⊗ₖ 1) + remainder A c₀ Y := by
  unfold secondBracket remainder
  rw [first_bracket,map_smul,map_sum]
  simp only [ad_leibniz,Finset.sum_add_distrib,smul_add,invariant_bracket,ad_first]

theorem interaction_test {c : ℝ} {Y : Matrix α α ℂ} (hc : A.cas Y = (c:ℂ) • Y) :
    liftLin A.casL (Zof A 2 c₀ * (Y ⊗ₖ (1:Matrix (Fin d) (Fin d) ℂ))) =
      (c:ℂ) • (Zof A 2 c₀ * (Y ⊗ₖ 1)) +
      (S.𝔤.Cadj:ℂ) • (Zof A 2 c₀ * (Y ⊗ₖ 1) - (c₀:ℂ) • (Y ⊗ₖ 1)) +
        (secondBracket A c₀ Y - remainder A c₀ Y) := by
  rw [← first_eq,operator_product,first_eq,lifted_Z,liftLin_apply,liftL_kron,
    Rep.casL_apply,hc,smul_kronecker,Matrix.mul_smul,Matrix.smul_mul,Matrix.sub_mul,
    Matrix.smul_mul,Matrix.one_mul,second_bracket,add_sub_cancel_right]
  abel

end Kpz.Profile.Casimir
