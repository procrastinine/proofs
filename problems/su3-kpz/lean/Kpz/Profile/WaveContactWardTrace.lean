import Kpz.Profile.WaveContactWardReduction
import Kpz.Profile.ScatterWardPositive

/-!
# Controlling the cross term of the resolvent

The trace over the site of a square is a product of two rectangular
matrices. For a normal matrix the two Gram products have the same
norm. Applied to the resolvent, this also bounds the trace of its
product with its imaginary part.
-/

noncomputable section

open Matrix Finset Kpz.CurrentBound

namespace Kpz.Profile.Scatter.Ward

open Recovery

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
  {Z R : Tensor ι d} {J : ℝ}


private def allEntries (A : Tensor ι d) : Matrix ι (Fin d × Fin d × ι) ℂ :=
  Matrix.of fun a b => A b.1 b.2.1 a b.2.2

omit [DecidableEq ι] in
private lemma allEntries_mul (A B : Tensor ι d) :
    allEntries A * (allEntries B)ᴴ = trace (A*Bᴴ) := by
  ext a b
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,allEntries,of_apply,conjTranspose_apply,
    trace,diag_apply,Matrix.sum_apply]
  rfl

variable [Nonempty ι] [NeZero d]

lemma trace_square (h : Rᴴ*R=R*Rᴴ) :
    hn (trace (R*R)) ≤ hn (trace (R*Rᴴ)) := by
  have he := rectangular_bound (allEntries R) (allEntries Rᴴ)
  rw [allEntries_mul,allEntries_mul,allEntries_mul,conjTranspose_conjTranspose,h] at he
  exact le_of_sq_le_sq (by linarith only [he]) (hn_nonneg _)

lemma Resolvent.normal (h : Resolvent Z R (imag J)) (hz : Zᴴ=Z) (hj : 0 < J) :
    Rᴴ*R=R*Rᴴ := by
  have ht := resolvent_sub h (h.starred hz)
  rw [h.skew hz] at ht
  exact smul_right_injective _ (mul_ne_zero two_ne_zero
    (show imag J ≠ 0 by unfold imag; exact mul_ne_zero (by exact_mod_cast hj.ne') Complex.I_ne_zero)) ht

omit [DecidableEq ι] [Nonempty ι] [NeZero d] in
lemma trace_reverseGram (h : Rᴴ*R=R*Rᴴ) :
    trace (reverseGram R) = trace (R*Rᴴ) := by
  rw [reverseGram,trace_transpose,← h]
  simp only [trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,transpose_apply]
  rw [sum_comm]

lemma Resolvent.cross_bound (h : Resolvent Z R (imag J)) (hz : Zᴴ=Z) (hj : 0 < J) :
    J*hn (trace (R*(R*Rᴴ))) ≤ hn (trace (R*Rᴴ)) := by
  have he := congrArg (fun X : Tensor ι d => trace (R*X)) (h.skew hz)
  rw [Matrix.mul_sub,trace_sub,Matrix.mul_smul,trace_smul] at he
  have ht := hn_add_le (trace (R*R)) (-trace (R*Rᴴ))
  rw [hn_neg,← sub_eq_add_neg,he,hn_smul,norm_mul,Complex.norm_ofNat,imag_norm,
    abs_of_pos hj] at ht
  linarith only [ht,trace_square (h.normal hz hj)]

omit [Nonempty ι] in
lemma trace_imaginary (A B : Matrix ι ι ℂ) :
    (trace (Aᴴ * B)).im ≤ hn A * hn B := by
  have he := re_trace_le A (-Complex.I • B)
  simpa only [hn_smul,norm_neg,Complex.norm_I,one_mul,Matrix.mul_smul,trace_smul,smul_eq_mul,
    neg_mul,Complex.neg_re,Complex.I_mul_re,neg_neg] using he

end Kpz.Profile.Scatter.Ward
