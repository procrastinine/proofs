import Kpz.ThermalTransport.TrainCost

/-!
# Stability of Boltzmann weights in a mixed eigenbasis

The two energies may fail to commute. Use a left eigenbasis of
one and a right eigenbasis of the other. Each matrix element of
the weight difference then admits a scalar bound by the energy
difference and the arithmetic mean of the two weights.
-/

noncomputable section

open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.ThermalState.WeightVariation

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {H K U V : Matrix ι ι ℂ} {β : ℝ}

private theorem scalar_mono :
    Monotone (fun x : ℝ => x * (Real.exp x + 1) - 2 * (Real.exp x - 1)) := by
  have hd (x : ℝ) : HasDerivAt (fun x : ℝ => x * (Real.exp x + 1) - 2 * (Real.exp x - 1))
      ((1:ℝ)*(Real.exp x + 1) + x * Real.exp x - 2*Real.exp x) x :=
    ((hasDerivAt_id' x).mul ((Real.hasDerivAt_exp x).add_const 1)).sub
      (((Real.hasDerivAt_exp x).sub_const 1).const_mul 2)
  apply monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt)
  intro x
  rw [(hd x).deriv]
  have ha := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [Real.exp_neg,mul_inv_cancel₀ (Real.exp_pos x).ne'] at ha
  linarith

private theorem scalar_ordered (a b : ℝ) (h : a ≤ b) :
    2*(Real.exp b-Real.exp a) ≤ (b-a)*(Real.exp b+Real.exp a) := by
  have he := mul_le_mul_of_nonneg_right (scalar_mono (sub_nonneg.mpr h)) (Real.exp_pos a).le
  simp only [Real.exp_zero,zero_mul,sub_self,mul_zero] at he
  rw [sub_mul,mul_assoc,mul_assoc 2,sub_mul,add_mul,one_mul,Real.exp_sub,
    div_mul_cancel₀ _ (Real.exp_pos a).ne',sub_mul,one_mul,
    div_mul_cancel₀ _ (Real.exp_pos a).ne'] at he
  linarith

private theorem scalar_gap (a b : ℝ) :
    2*|Real.exp a-Real.exp b| ≤ |a-b| *(Real.exp a+Real.exp b) := by
  rcases le_total a b with h|h
  · rw [abs_sub_comm,abs_sub_comm a,abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)),
      abs_of_nonneg (sub_nonneg.mpr h),add_comm]
    exact scalar_ordered _ _ h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact scalar_ordered _ _ h

structure Frame (H : Matrix ι ι ℂ) where
  U : Matrix ι ι ℂ
  r : ι → ℝ
  unit : Uᴴ * U = 1
  co : U * Uᴴ = 1
  diag : H = U * diagonal (fun i => (r i:ℂ)) * Uᴴ

theorem frame (hh : Hᴴ = H) : Nonempty (Frame H) := by
  have h : H.IsHermitian := hh
  refine ⟨h.eigenvectorUnitary,h.eigenvalues,?_,?_,?_⟩
  · exact mem_unitaryGroup_iff'.mp h.eigenvectorUnitary.2
  · exact mem_unitaryGroup_iff.mp h.eigenvectorUnitary.2
  · have he := h.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at he
    exact he

namespace Frame

def w (P : Frame H) (β : ℝ) (i : ι) := Real.exp (β * -P.r i)

theorem wpos (P : Frame H) (β : ℝ) (i : ι) : 0 < P.w β i := Real.exp_pos _

theorem weight_diag (P : Frame H) (β : ℝ) :
    weight H β = P.U * diagonal (fun i => (P.w β i:ℂ)) * P.Uᴴ := by
  have hi : IsUnit P.U := ⟨⟨P.U,P.Uᴴ,P.co,P.unit⟩,rfl⟩
  have hn : β • (-H) = P.U * diagonal (fun i => ((β * -P.r i:ℝ):ℂ)) * P.U⁻¹ := by
    rw [Matrix.inv_eq_left_inv P.unit,smul_neg]
    conv_lhs => rw [P.diag]
    rw [← Matrix.smul_mul,← Matrix.mul_smul,← Matrix.diagonal_smul,
      ← Matrix.neg_mul,← Matrix.mul_neg,Matrix.diagonal_neg]
    simp [Complex.real_smul]
  rw [weight,hn,Matrix.exp_conj _ _ hi, Matrix.inv_eq_left_inv P.unit,
    Matrix.exp_diagonal,Pi.exp_def]
  simp only [w,← Complex.exp_eq_exp_ℂ,← Complex.ofReal_exp]

theorem mass (P : Frame H) (β : ℝ) : (partition H β).re = ∑ i, P.w β i := by
  rw [partition,P.weight_diag,trace_mul_cycle,P.unit,one_mul,trace_diagonal]
  simp only [Complex.re_sum,Complex.ofReal_re]

private theorem mixed {r s : ι → ℝ} (hU : Uᴴ*U=1) (hV : Vᴴ*V=1)
    (he : H = U * diagonal (fun i => (r i:ℂ)) * Uᴴ)
    (hf : K = V * diagonal (fun i => (s i:ℂ)) * Vᴴ) (i j : ι) :
    (Uᴴ * (H-K) * V) i j = ((r i - s j:ℝ):ℂ) * (Uᴴ*V) i j := by
  rw [he,hf,Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,hU,
    one_mul,Matrix.mul_assoc,Matrix.mul_assoc Uᴴ,Matrix.mul_assoc _ Vᴴ,hV,mul_one,
    ← Matrix.mul_assoc Uᴴ]
  simp only [Matrix.sub_apply,diagonal_mul,mul_diagonal,Complex.ofReal_sub,sub_mul]
  ring

theorem gap (P : Frame H) (Q : Frame K) (β : ℝ) (i j : ι) :
    ‖(P.Uᴴ * (weight H β - weight K β) * Q.U) i j‖ ≤
      |β|/2*(P.w β i+Q.w β j) * ‖(P.Uᴴ*(H-K)*Q.U) i j‖ := by
  rw [mixed P.unit Q.unit (P.weight_diag β) (Q.weight_diag β),
    mixed P.unit Q.unit P.diag Q.diag,norm_mul,norm_mul,Complex.norm_real,
    Complex.norm_real,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have h := scalar_gap (β * -P.r i) (β * -Q.r j)
  rw [show β * -P.r i - β * -Q.r j = -(β * (P.r i-Q.r j)) by ring,abs_neg,abs_mul] at h
  unfold w
  rw [Real.norm_eq_abs,Real.norm_eq_abs]
  linarith

end Frame
end Kpz.ThermalState.WeightVariation

