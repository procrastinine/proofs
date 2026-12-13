import Kpz.Profile.WaveBrackets

/-!
# A lower bound for the Casimir fluctuations

The error in testing the second moment can be controlled by two
quadratic forms. The first is the energy of the second derivatives of
the original observable. The other is the site Casimir applied by left
multiplication to the double commutator. This estimate is uniform in
the auxiliary representation.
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

lemma site_power (hS : IsDefiningSU S) (X : Matrix (α × Fin d) (α × Fin d) ℂ) :
    ∑ b, hn ((1 ⊗ₖ S.V.T b) * X)^2 ≤ ((d:ℝ)/2)*hn X^2 := by
  have he : ∑ b, S.V.T b * S.V.T b = (((d:ℝ)/2 - 1/(2*d):ℝ):ℂ) • 1 := by
    have h := hS.sum_mul_mul 1
    simp only [Matrix.mul_one,trace_one,Fintype.card_fin,← sub_smul,smul_smul] at h
    rw [h]
    congr 1
    push_cast
    ring
  have ht (b : Fin N) : hn ((1 ⊗ₖ S.V.T b) * X)^2 =
      pair X ((1 ⊗ₖ (S.V.T b * S.V.T b))*X) := by
    rw [← pair_self,pair_left_mul _ _ _ (second_hermitian _),← Matrix.mul_assoc,
      ← mul_kronecker_mul,Matrix.one_mul]
  simp_rw [ht]
  rw [← pair_sum,← Finset.sum_mul,← kron_sum,he,kronecker_smul,one_kronecker_one,
    Matrix.smul_mul,Matrix.one_mul,pair_smul,pair_self]
  exact mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (sq_nonneg _)

private lemma cross_control (X Y : Matrix α α ℂ) {t : ℝ} (ht : 0 < t) :
    2*pair X Y ≤ t*hn X^2 + t⁻¹*hn Y^2 := by
  refine (mul_le_mul_of_nonneg_left (pair_le X Y) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  field_simp
  nlinarith only [sq_nonneg (t*hn X-hn Y)]

lemma remainder_pair_le (hS : IsDefiningSU S) (c₀ : ℝ)
    (hy : hn Y = 1) (hc : A.cas Y = (c:ℂ) • Y)
    (H : Matrix (α × Fin d) (α × Fin d) ℂ) :
    pair (remainder A c₀ Y) H ≤ 8*d*c^2 + hn H^2/8 := by
  let U (b : Fin N) := adM (Zof A 2 c₀) (adM (A.T b) Y ⊗ₖ 1)
  let V (b : Fin N) := (1 ⊗ₖ S.V.T b)*H
  have hd := dimension_real S
  have hu : ∑ b, hn (U b)^2 = 2*c^2 := by
    have hs (b) : A.cas (adM (A.T b) Y) = (c:ℂ) • adM (A.T b) Y := by
      rw [casimir_ad,hc,map_smul]
    unfold U
    simp_rw [fun b => first_norm hS c₀ (hs b)]
    rw [← Finset.mul_sum,energy A hc,hy]
    ring
  unfold remainder
  rw [← Complex.ofReal_ofNat,pair_smul_left,pair_sum_left,Finset.mul_sum]
  calc
    _ ≤ ∑ b, (4*d*hn (U b)^2 + (4*(d:ℝ))⁻¹*hn (V b)^2) := by
      refine Finset.sum_le_sum fun b _ => ?_
      rw [pair_left_mul _ _ _ (second_hermitian _)]
      exact cross_control _ _ (by positivity)
    _ ≤ 4*d*(2*c^2) + (4*(d:ℝ))⁻¹*((d:ℝ)/2*hn H^2) := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hu]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (site_power hS H) (by positivity))
    _ = _ := by field_simp; ring

def residual (A : Rep S.𝔤 α) (c : ℝ) (X : Matrix (α × Fin d) (α × Fin d) ℂ) :=
  liftLin A.casL X - (c:ℂ) • X

lemma residual_symm (A : Rep S.𝔤 α) (c : ℝ) (X Y : Matrix (α × Fin d) (α × Fin d) ℂ) :
    pair X (residual A c Y) = pair (residual A c X) Y := by
  rw [residual,residual,pair_sub,pair_sub_left,lifted_symm,pair_smul,pair_smul_left]

theorem interaction_covariance (hS : IsDefiningSU S) (hw : 0 < W)
    (hz : Zof A 2 c₀ * Zof A 2 c₀ = (W:ℂ) • 1)
    (hy : hn Y = 1) (hc : A.cas Y = (c:ℂ) • Y) :
    pair (Zof A 2 c₀ * (Y ⊗ₖ 1)) (residual A c (vcj (Rof A 2 c₀ W 0) Y)) =
      -(2*W)⁻¹ * (8*W*c - pair (remainder A c₀ Y) (secondBracket A c₀ Y) - 2*d*c₀*c) := by
  have hd (B : Matrix (α × Fin d) (α × Fin d) ℂ) :
      residual A c (Y ⊗ₖ 1 - B) = -residual A c B := by
    rw [residual,residual,map_sub,liftLin_apply,liftL_kron,Rep.casL_apply,hc,
      smul_kronecker,smul_sub]
    abel
  have hm (r : ℂ) (B : Matrix (α × Fin d) (α × Fin d) ℂ) :
      residual A c (r • B) = r • residual A c B := by
    rw [residual,residual,map_smul,smul_sub,smul_comm (c:ℂ) r]
  rw [image_difference hw hz,hd,hm,← neg_smul,← Complex.ofReal_neg,pair_smul,
    residual_symm,residual,interaction_test A c₀ hc,add_assoc,add_sub_cancel_left,
    pair_add_left,pair_smul_left,pair_sub_left,orthogonal_test hz,pair_smul_left,bracket_pair hS _ hc,
    pair_sub_left,pair_self,second_norm hS hz hc,hS.Cadj (dimension_pos hS),hy]
  ring

/-- The fluctuation detected by a single interaction is at least 2c
when the Casimir is small compared with the squared width. -/
theorem interaction_covariance_lower [NeZero d] (hS : IsDefiningSU S) (hw : 0 < W)
    (hz : Zof A 2 c₀ * Zof A 2 c₀ = (W:ℂ) • 1)
    (hy : hn Y = 1) (hc : A.cas Y = (c:ℂ) • Y)
    (hc₀ : 0 ≤ c) (hlarge : (d:ℝ)^2 ≤ W) (hsmall : 8*d*c ≤ W) :
    2*c ≤ -pair (Zof A 2 c₀ * (Y ⊗ₖ 1)) (residual A c (vcj (Rof A 2 c₀ W 0) Y)) := by
  have hr := remainder_pair_le hS c₀ hy hc (secondBracket A c₀ Y)
  rw [second_norm hS hz hc,hy,one_pow,mul_one] at hr
  have hs : (d:ℝ)*c₀ ≤ W := by nlinarith only [shift_bound hz hy,hlarge,sq_nonneg ((d:ℝ)-c₀)]
  rw [interaction_covariance hS hw hz hy hc,neg_mul,neg_neg,inv_mul_eq_div,
    le_div_iff₀ (by positivity)]
  nlinarith only [hr,mul_le_mul_of_nonneg_right hs hc₀,mul_le_mul_of_nonneg_right hsmall hc₀]

end Kpz.Profile.Casimir
