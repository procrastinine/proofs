import Kpz.Profile.ScatterMomentForm

/-!
# A norm estimate from the imaginary part of a quadratic form

Taking the skew-adjoint part of a test preserves the real part of
its derivative. A two-vector polarization identity bounds its operator
norm by testing only imaginary parts of diagonal entries.
-/

noncomputable section
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap

namespace Kpz.Profile.Optical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T : H →L[ℂ] H} {C : ℝ}

/-- The skew-adjoint part divided by the proposed norm bound. -/
def skewTest (C : ℝ) (T : H →L[ℂ] H) : H →L[ℂ] H :=
  (((2*C:ℝ):ℂ)⁻¹) • (T - adjoint T)

omit [CompleteSpace H] in
lemma norm_skew (ht : ∀ x y, ⟪T x,y⟫_ℂ = -⟪x,T y⟫_ℂ)
    (hb : ∀ x, |(⟪x,T x⟫_ℂ).im| ≤ ‖x‖^2) : ‖T‖ ≤ 1 := by
  refine T.opNorm_le_bound zero_le_one fun y => ?_
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  let x := -Complex.I • T y
  have hx : ‖x‖ = ‖T y‖ := by unfold x;rw [norm_smul,norm_neg,Complex.norm_I,one_mul]
  have hxy : (⟪x,T y⟫_ℂ).im = ‖T y‖ ^ 2 := by
    unfold x
    rw [inner_smul_left,map_neg,Complex.conj_I,neg_neg,Complex.mul_im,Complex.I_re,
      Complex.I_im,zero_mul,one_mul,zero_add]
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) (T y)).symm
  have hyx : (⟪y,T x⟫_ℂ).im = ‖T y‖^2 := by
    rw [←hxy,← inner_conj_symm y (T x),ht,Complex.conj_im,Complex.neg_im,neg_neg]
  have hp := (abs_le.mp (hb (x+y))).2
  have hm := (abs_le.mp (hb (x-y))).1
  rw [map_add,inner_add_left,inner_add_right,inner_add_right,Complex.add_im,Complex.add_im,
    Complex.add_im,hxy,hyx,norm_add_sq (𝕜 := ℂ),hx] at hp
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,Complex.sub_im,Complex.sub_im,
    Complex.sub_im,hxy,hyx,norm_sub_sq (𝕜 := ℂ),hx] at hm
  linarith

theorem skewTest_contraction (hc : 0 < C)
    (h : ∀ x, |(⟪x,T x⟫_ℂ).im| ≤ C * ‖x‖^2) : ‖skewTest C T‖ ≤ 1 := by
  apply norm_skew
  · intro x y
    rw [skewTest,smul_apply,smul_apply,sub_apply,sub_apply,inner_smul_left,inner_smul_right,
      map_inv₀,Complex.conj_ofReal,inner_sub_left,inner_sub_right,adjoint_inner_left,
      adjoint_inner_right]
    ring
  · intro x
    rw [skewTest,smul_apply,sub_apply,inner_smul_right,inner_sub_right,adjoint_inner_right,
      ←inner_conj_symm (T x) x,←Complex.ofReal_inv,Complex.im_ofReal_mul,
      Complex.sub_im,Complex.conj_im,abs_mul,abs_of_pos (by positivity : 0 < (2*C)⁻¹),
      inv_mul_le_iff₀ (by positivity)]
    rw [sub_neg_eq_add,←two_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_assoc]
    exact mul_le_mul_of_nonneg_left (h x) (by positivity)

end Kpz.Profile.Optical
