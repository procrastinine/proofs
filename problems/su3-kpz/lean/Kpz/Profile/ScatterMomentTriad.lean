import Kpz.Profile.ScatterMomentSkewNorm

/-!
# A simultaneous test of three phases

For two contractions A and B, the imaginary part of their cross
term is controlled by the product of the lengths of their sum and
difference on a vector. The parallelogram identity thus constrains
the cross term and the single-row difference simultaneously.
-/

noncomputable section

open Real ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Optical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A B : H →L[ℂ] H} {h S : ℝ} {z : ℂ}

def triad (A B : H →L[ℂ] H) (z : ℂ) (h : ℝ) :=
  ((1-2*h^2:ℝ):ℂ) • z • (B-A) + (h:ℂ) • (adjoint A * B)

lemma triad_scalar {X d s : ℝ} (hp : 0 ≤ 1-2*h^2) (hs : 0 < S)
    (he : S^2 = 1-h^2) (hn : d^2+s^2 ≤ 4*X^2) :
    (1-2*h^2)*(X*d) + h*(s*d/2) ≤ 2*S^3*X^2 := by
  have h₁ := mul_nonneg hp (sq_nonneg (d-2*S*X))
  have h₂ := sq_nonneg (h*d-S*s)
  have h₃ := mul_le_mul_of_nonneg_left hn (sq_nonneg S)
  apply le_of_mul_le_mul_left _ (show 0 < 4*S by positivity)
  linear_combination h₁ + h₂ + h₃ -
    (8*S^2*X^2+d^2)*he

omit [CompleteSpace H] in
lemma mixed_im_le (x y : H) :
    |(⟪x,y⟫_ℂ).im| ≤ ‖x+y‖*‖y-x‖/2 := by
  have he : (⟪x+y,y-x⟫_ℂ).im = 2*(⟪x,y⟫_ℂ).im := by
    rw [inner_add_left,inner_sub_right,inner_sub_right,←inner_conj_symm y x,
      Complex.add_im,Complex.sub_im,Complex.sub_im,Complex.conj_im,
      inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K]
    simp only [RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,Complex.ofReal_im]
    ring
  have h₀ := (Complex.abs_im_le_norm ⟪x+y,y-x⟫_ℂ).trans (norm_inner_le_norm _ _)
  rw [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h₀
  linarith

lemma triad_diagonal (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (hz : ‖z‖ ≤ 1)
    (hh : 0 ≤ h) (hp : 0 ≤ 1-2*h^2) (hs : 0 < S) (he : S^2 = 1-h^2) (x : H) :
    |(⟪x,triad A B z h x⟫_ℂ).im| ≤ (2*S^3)*‖x‖^2 := by
  have ha : ‖A x‖ ≤ ‖x‖ := (A.le_of_opNorm_le hA _).trans_eq (one_mul _)
  have hb : ‖B x‖ ≤ ‖x‖ := (B.le_of_opNorm_le hB _).trans_eq (one_mul _)
  have hsum : ‖B x-A x‖^2+‖A x+B x‖^2 ≤ 4*‖x‖^2 := by
    rw [norm_sub_rev,norm_sub_sq (𝕜 := ℂ),norm_add_sq (𝕜 := ℂ)]
    linarith [pow_le_pow_left₀ (norm_nonneg _) ha 2,pow_le_pow_left₀ (norm_nonneg _) hb 2]
  have hdiff : |(z*⟪x,B x-A x⟫_ℂ).im| ≤ ‖x‖*‖B x-A x‖ := by
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans (norm_inner_le_norm _ _)
  rw [triad,add_apply,smul_apply,smul_apply,smul_apply,sub_apply,mul_apply_eq_comp,
    inner_add_right,inner_smul_right,inner_smul_right,inner_smul_right,adjoint_inner_right,
    Complex.add_im,Complex.im_ofReal_mul,Complex.im_ofReal_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hp,abs_mul,abs_of_nonneg hh]
  exact (add_le_add (mul_le_mul_of_nonneg_left hdiff hp)
    (mul_le_mul_of_nonneg_left (mixed_im_le _ _) hh)).trans (triad_scalar hp hs he hsum)

theorem triad_contraction (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (hz : ‖z‖ ≤ 1)
    (hh : 0 ≤ h) (hp : 0 ≤ 1-2*h^2) (hs : 0 < S) (he : S^2 = 1-h^2) :
    ‖skewTest (2*S^3) (triad A B z h)‖ ≤ 1 :=
  skewTest_contraction (by positivity) (triad_diagonal hA hB hz hh hp hs he)

end Kpz.Profile.Optical
