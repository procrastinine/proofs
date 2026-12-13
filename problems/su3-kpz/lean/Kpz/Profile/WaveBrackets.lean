import Kpz.Profile.WaveLeibniz
import Kpz.Profile.WaveDrift
import Kpz.Profile.WaveGap

/-!
# Size of the second bracket

For the interaction Z with Z² = W the double commutator H equals twice
Z times the first commutator. Pairing with the original observable and
with Z times that observable determines both coefficients needed in
the second moment test.
-/
noncomputable section
open Matrix
open scoped Kronecker
namespace Kpz.Profile.Casimir

open Kpz.CurrentBound Kpz.LaxFamily
variable {α : Type} [Fintype α] [DecidableEq α]
variable {N d : ℕ} {S : Kpz.LaxFamily.Setting N d}
variable {A : Rep S.𝔤 α} {c c₀ W : ℝ}
variable {Y : Matrix α α ℂ}

lemma embedded_norm [NeZero d] (Y : Matrix α α ℂ) :
    hn (Y ⊗ₖ (1:Matrix (Fin d) (Fin d) ℂ))^2 = (d:ℝ)*hn Y^2 := by
  rw [← pair_self,kron_pair,pair_self,Fintype.card_fin]

lemma interaction_pair (hz : Zof A 2 c₀ * Zof A 2 c₀ = (W:ℂ) • 1)
    (X Y : Matrix (α × Fin d) (α × Fin d) ℂ) :
    pair (Zof A 2 c₀ * X) (Zof A 2 c₀ * Y) = W*pair X Y := by
  rw [pair_left_mul _ _ _ (Zof_herm _ _ _),← Matrix.mul_assoc,hz,
    Matrix.smul_mul,Matrix.one_mul,pair_smul]

lemma interaction_norm (hz : Zof A 2 c₀ * Zof A 2 c₀ = (W:ℂ) • 1)
    (X : Matrix (α × Fin d) (α × Fin d) ℂ) :
    hn (Zof A 2 c₀ * X)^2 = W*hn X^2 := by
  rw [← pair_self,interaction_pair hz,pair_self]

lemma double_commutator (hz : Zof A 2 c₀ * Zof A 2 c₀ = (W:ℂ) • 1) (Y : Matrix α α ℂ) :
    secondBracket A c₀ Y =
      (2:ℂ) • (Zof A 2 c₀ * adM (Zof A 2 c₀) (Y ⊗ₖ 1)) := by
  have he (M : Matrix (α × Fin d) (α × Fin d) ℂ) :
      adM (Zof A 2 c₀) M * Zof A 2 c₀ = -(Zof A 2 c₀ * adM (Zof A 2 c₀) M) := by
    rw [adM_apply'',Matrix.sub_mul,Matrix.mul_sub,← Matrix.mul_assoc (Zof A 2 c₀) (Zof A 2 c₀),
      Matrix.mul_assoc M,hz,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,
      neg_sub,Matrix.mul_assoc]
  unfold secondBracket
  rw [adM_apply'',he,sub_neg_eq_add,two_smul]

lemma bracket_pair (hS : IsDefiningSU S) (c₀ : ℝ) (hc : A.cas Y = (c:ℂ) • Y) :
    pair (Y ⊗ₖ 1) (secondBracket A c₀ Y) = 2*c*hn Y^2 := by
  unfold secondBracket
  rw [weighted_pair,adM_apply'',adM_apply'',trR_Zof_double_comm,hc,
    hS.cV ⟨0,dimension_pos hS⟩,Fintype.card_fin,pair_smul,pair_smul,pair_self]
  have hd := dimension_real S
  field_simp

lemma first_norm (hS : IsDefiningSU S) (c₀ : ℝ) (hc : A.cas Y = (c:ℂ) • Y) :
    hn (adM (Zof A 2 c₀) (Y ⊗ₖ 1))^2 = 2*c*hn Y^2 := by
  rw [← pair_self,pair_ad _ _ _ (Zof_herm _ _ _)]
  exact bracket_pair hS c₀ hc

lemma second_norm (hS : IsDefiningSU S) (hz : Zof A 2 c₀ * Zof A 2 c₀ = (W:ℂ) • 1)
    (hc : A.cas Y = (c:ℂ) • Y) :
    hn (secondBracket A c₀ Y)^2 = 8*W*c*hn Y^2 := by
  rw [double_commutator hz,hn_smul,mul_pow,interaction_norm hz,first_norm hS _ hc]
  norm_num
  ring

lemma orthogonal_test (hz : Zof A 2 c₀ * Zof A 2 c₀ = (W:ℂ) • 1) (Y : Matrix α α ℂ) :
    pair (Zof A 2 c₀ * (Y ⊗ₖ 1)) (secondBracket A c₀ Y) = 0 := by
  rw [double_commutator hz,← Complex.ofReal_ofNat,pair_smul,interaction_pair hz,
    weighted_pair,adM_apply'',trR_sub,trR_mul_kron,trR_kron_mul,trR_Zof]
  simp [pair]

lemma shift_bound [NeZero d] (hz : Zof A 2 c₀ * Zof A 2 c₀ = (W:ℂ) • 1)
    (hy : hn Y = 1) : c₀^2 ≤ W := by
  let M := Y ⊗ₖ (1:Matrix (Fin d) (Fin d) ℂ)
  let B := Zof A 2 c₀*M
  have hm : hn M^2 = d := by rw [embedded_norm,hy,one_pow,mul_one]
  have hb : hn B^2 = W*d := by rw [interaction_norm hz,hm]
  have hp : pair M B = d*c₀ := by
    unfold M B
    rw [weighted_pair,trR_mul_kron,trR_Zof,Matrix.smul_mul,Matrix.one_mul,
      pair_smul,pair_self,hy,one_pow,mul_one,Fintype.card_fin]
  have hs : 0 ≤ pair (B-(c₀:ℂ) • M) (B-(c₀:ℂ) • M) := by
    rw [pair_self]
    exact sq_nonneg _
  rw [pair_sub_left,pair_smul_left,pair_sub,pair_sub,pair_smul,pair_smul,
    pair_symm B M,pair_self,pair_self,hp,hb,hm] at hs
  exact le_of_mul_le_mul_right (by nlinarith only [hs]) (dimension_real S)

lemma image_difference (hw : 0 < W) (hz : Zof A 2 c₀ * Zof A 2 c₀ = (W:ℂ) • 1)
    (Y : Matrix α α ℂ) :
    vcj (Rof A 2 c₀ W 0) Y = Y ⊗ₖ 1 -
      (((2*W)⁻¹:ℝ):ℂ) • secondBracket A c₀ Y := by
  rw [vcj_apply,conj_Rof _ _ _ _ _ (by positivity),sandwich _ _ _ _ hz]
  simp only [Complex.ofReal_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_add,
    mul_zero,zero_smul,add_zero,Complex.ofReal_inv,Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  have h : (W:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
  rw [smul_sub,smul_smul,smul_smul,inv_mul_cancel₀ h,one_smul,_root_.mul_inv_rev,one_div,
    secondBracket,adM_apply'',adM_apply'']

end Kpz.Profile.Casimir
