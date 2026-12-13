module

public import Kpz.Profile.WaveSquareBlocks

/-!
# Energy pairings for a Hilbert--Schmidt ideal

The argument needs only the ideal norm inequalities, the inclusions into
bounded operators and the adjoint rules for left and right multiplication.
These rules suffice for the skew cancellations and the positivity of
products on opposite sides of the error.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace

namespace Kpz.Profile.UniformColour.Certificate.Square

open Schur

/-- Multiplication by a bounded operator acts on either side of the
Hilbert--Schmidt space. The inner product takes real values. -/
structure HilbertIdeal (E A : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedRing A] [NormedAlgebra ℝ A] [StarRing A] where
  op : E →ₗ[ℝ] A
  faithful : Function.Injective op
  bound : ∀ X, ‖op X‖ ≤ ‖X‖
  left : A → E → E
  right : A → E → E
  op_left : ∀ S X, op (left S X) = S * op X
  op_right : ∀ S X, op (right S X) = op X * S
  norm_left : ∀ S X, ‖left S X‖ ≤ ‖S‖*‖X‖
  norm_right : ∀ S X, ‖right S X‖ ≤ ‖X‖*‖S‖
  adjoint_left : ∀ S X Y, ⟪X,left S Y⟫ = ⟪left (star S) X,Y⟫
  adjoint_right : ∀ S X Y, ⟪X,right S Y⟫ = ⟪right (star S) X,Y⟫

namespace HilbertIdeal

variable {E A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℝ A] [StarRing A]

variable (I : HilbertIdeal E A) (S T K Z : A) (X Y : E)

def sandwich := I.right T (I.left S X)

def ad := I.left S X - I.right S X

def skew := (1/2:ℝ) • (I.sandwich Z Z X - I.sandwich (star Z) (star Z) X)

def normal := (1/2:ℝ) • (X + I.sandwich K K X)

lemma op_sandwich : I.op (I.sandwich S T X) = S * I.op X * T := by
  rw [sandwich,I.op_right,I.op_left]

lemma op_ad : I.op (I.ad S X) = bracket S (I.op X) := by
  rw [ad,map_sub,I.op_left,I.op_right,bracket]

lemma op_skew : I.op (I.skew Z X) = rotation Z (I.op X) := by
  rw [skew,map_smul,map_sub,I.op_sandwich,I.op_sandwich,rotation]

lemma op_normal : I.op (I.normal K X) = (1/2:ℝ) • (I.op X + K * I.op X * K) := by
  rw [normal,map_smul,map_add,I.op_sandwich]

lemma ad_norm (hs : ‖S‖ ≤ 1) : ‖I.ad S X‖ ≤ 2*‖X‖ := by
  unfold ad
  apply (norm_sub_le _ _).trans
  linarith only [I.norm_left S X,I.norm_right S X,
    mul_le_mul_of_nonneg_right hs (norm_nonneg X)]

lemma sandwich_norm (hs : ‖S‖ ≤ 1) (ht : ‖T‖ ≤ 1) : ‖I.sandwich S T X‖ ≤ ‖X‖ := by
  apply (I.norm_right T _).trans
  apply (mul_le_of_le_one_right (norm_nonneg _) ht).trans
  exact (I.norm_left S X).trans (mul_le_of_le_one_left (norm_nonneg _) hs)

lemma skew_norm (hz : ‖Z‖ ≤ 1) (hz' : ‖star Z‖ ≤ 1) : ‖I.skew Z X‖ ≤ ‖X‖ := by
  rw [skew,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
  have h := (norm_sub_le _ _).trans
    (add_le_add (I.sandwich_norm Z Z X hz hz)
      (I.sandwich_norm (star Z) (star Z) X hz' hz'))
  linarith only [h]

lemma normal_commutes (hk : K*K = 1) :
    I.left K (I.normal K X) = I.right K (I.normal K X) := by
  apply I.faithful
  rw [I.op_left,I.op_right,I.op_normal,mul_smul_comm,smul_mul_assoc,mul_add,add_mul,
    ← mul_assoc K (K * I.op X),← mul_assoc K K,hk,one_mul,
    mul_assoc (K * I.op X),hk,mul_one,add_comm]

lemma normal_orthogonal (hk : K*K = 1) (hs : star K = K) :
    ⟪I.normal K X,I.ad K Y⟫ = 0 := by
  rw [ad,inner_sub_right,I.adjoint_left,I.adjoint_right,hs,I.normal_commutes K X hk,sub_self]

lemma ad_skew (hs : star S = -S) : ⟪X,I.ad S X⟫ = 0 := by
  have hl : I.left (-S) X = -I.left S X :=
    I.faithful (by rw [I.op_left,map_neg,I.op_left,neg_mul])
  have hr : I.right (-S) X = -I.right S X :=
    I.faithful (by rw [I.op_right,map_neg,I.op_right,mul_neg])
  have he := I.adjoint_left S X X
  have hf := I.adjoint_right S X X
  rw [hs,hl,inner_neg_left,real_inner_comm X] at he
  rw [hs,hr,inner_neg_left,real_inner_comm X] at hf
  rw [ad,inner_sub_right]
  linarith only [he,hf]

lemma sandwich_adjoint : ⟪X,I.sandwich S T Y⟫ = ⟪I.sandwich (star S) (star T) X,Y⟫ := by
  have he : I.left (star S) (I.right (star T) X) = I.sandwich (star S) (star T) X :=
    I.faithful (by rw [I.op_left,I.op_right,I.op_sandwich,mul_assoc])
  rw [sandwich,I.adjoint_right,I.adjoint_left,he]

lemma sandwich_positive (hs : ∃ A, S = star A * A) (ht : ∃ B, T = star B * B) :
    0 ≤ ⟪X,I.sandwich S T X⟫ := by
  obtain ⟨A,rfl⟩ := hs
  obtain ⟨B,rfl⟩ := ht
  have he : I.sandwich (star A * A) (star B * B) X =
      I.sandwich (star A) B (I.sandwich A (star B) X) := by
    apply I.faithful
    simp only [I.op_sandwich,mul_assoc]
  rw [he,I.sandwich_adjoint,star_star,real_inner_self_eq_norm_sq]
  exact sq_nonneg _

lemma skew_sandwich (hs : star K = K) (hc : K*T = T*K) :
    ⟪X,I.left K (I.sandwich T T X - I.sandwich (star T) (star T) X)⟫ = 0 := by
  have he : I.left K (I.sandwich T T X - I.sandwich (star T) (star T) X) =
      I.sandwich (T*K) T X - I.sandwich (star (T*K)) (star T) X := by
    apply I.faithful
    simp only [I.op_left,I.op_sandwich,map_sub]
    rw [star_mul,hs,← hc]
    noncomm_ring
  rw [he,inner_sub_right,I.sandwich_adjoint,real_inner_comm X,sub_self]

lemma normal_bound {F : ℝ} (hk : ‖K‖ ≤ 1) (hk' : K*K = 1)
    (hd : ∃ D, I.op D = (K+I.op X)*(K+I.op X)-1 ∧ ‖D‖ ≤ F) :
    2 * ‖I.normal K X‖ ≤ F + ‖X‖^2 := by
  obtain ⟨D,he,hD⟩ := hd
  have hh : X + I.sandwich K K X = I.left K (D - I.left (I.op X) X) := by
    apply I.faithful
    simp only [map_add,I.op_sandwich,I.op_left,map_sub,he,add_mul,mul_add,mul_sub,hk',
      mul_one,← mul_assoc K K,one_mul]
    noncomm_ring
  rw [normal,hh,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2),
    ← mul_assoc,show (2:ℝ)*(1/2) = 1 by norm_num,one_mul]
  apply (I.norm_left _ _).trans
  apply (mul_le_of_le_one_left (norm_nonneg _) hk).trans
  refine (norm_sub_le _ _).trans (add_le_add hD ((I.norm_left _ _).trans ?_))
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right (I.bound X) (norm_nonneg _)

end HilbertIdeal

end Kpz.Profile.UniformColour.Certificate.Square
