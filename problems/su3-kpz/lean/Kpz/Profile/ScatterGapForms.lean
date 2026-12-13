import Kpz.Profile.ScatterBlockNorm
import Kpz.Profile.WaveCasimir

/-!
# Hilbert–Schmidt estimates for commutators

A commutator in a trace pairing can be transferred to the other
factor. We keep operator norms on the factors acting by multiplication
so that the estimates are independent of the register dimension.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter.Gap

open Casimir

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (A B C : Matrix ι ι ℂ)

lemma left_hn : hn (A * B) ≤ ‖A‖ * hn B := by
  rw [← hr_eq_hn, ← hr_eq_hn]
  exact hr_mul_le (norm_nonneg A) (fun v => A.l2_opNorm_mulVec (WithLp.toLp 2 v)) B

lemma right_hn : hn (A * B) ≤ hn A * ‖B‖ := by
  rw [← hn_adjoint, conjTranspose_mul]
  refine (left_hn _ _).trans ?_
  rw [hn_adjoint, l2_opNorm_conjTranspose, mul_comm]

lemma sub_hn : hn (A - B) ≤ hn A + hn B := by
  rw [sub_eq_add_neg, ← hn_neg B]
  exact hn_add_le _ _

lemma abs_pair : |pair A B| ≤ hn A * hn B := by
  have h := pair_le A (-B)
  rw [hn_neg, pair, Matrix.mul_neg, trace_neg, Complex.neg_re] at h
  exact abs_le.mpr ⟨neg_le.mp h,pair_le A B⟩

lemma ad_transfer : pair A (adM B C) = pair (adM Bᴴ A) C := by
  simp only [pair, adM_apply'', conjTranspose_sub, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_sub, trace_sub]
  rw [Matrix.mul_assoc Aᴴ B, Matrix.mul_assoc B Aᴴ, trace_mul_comm B, Matrix.mul_assoc]

lemma ad_antisymm : adM A B = -adM B A := by
  rw [adM_apply'', adM_apply'', neg_sub]

lemma adjoint_ad : (adM A B)ᴴ = adM Bᴴ Aᴴ := by
  rw [adM_apply'', adM_apply'', conjTranspose_sub, conjTranspose_mul, conjTranspose_mul]

lemma abs_pair_sum {β : Type} [Fintype β] (F : β → Matrix ι ι ℂ) :
    |pair A (∑ i, F i)| ≤ ∑ i, |pair A (F i)| := by
  rw [pair_sum]
  exact abs_sum_le_sum_abs _ _

lemma column_energy {d : ℕ} (W : Matrix (Fin d) (Fin d) (Matrix ι ι ℂ))
    (hw : Wᴴ * W = 1) (j : Fin d) : ∑ i, hn (W i j * A)^2 = hn A^2 := by
  have h : ∑ i, (W i j)ᴴ * W i j = 1 := by
    have he := congrArg (fun M => M j j) hw
    change (Wᴴ * W) j j = (1 : Matrix (Fin d) (Fin d) (Matrix ι ι ℂ)) j j at he
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at he
    exact he
  simp only [hn_sq, conjTranspose_mul, Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc (W _ j)ᴴ]
  rw [← Complex.re_sum, ← trace_sum, ← Matrix.mul_sum, ← Matrix.sum_mul, h, Matrix.one_mul]

end Kpz.Profile.Scatter.Gap
