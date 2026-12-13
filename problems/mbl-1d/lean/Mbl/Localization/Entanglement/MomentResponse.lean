module

public import Mbl.Localization.Entanglement.MomentTrace
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Differentiating a matrix moment

For a matrix path with first and second derivatives B and C, differentiate
the trace of B times an odd power. The second derivatives will add up to
minus the original matrix for phase rotations, and all remaining terms
are bounded by the sum of the squares of the first derivatives.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization.Entanglement

open Matrix Finset Mbl.Memory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate

namespace Moment

variable {I K : Type*} [Fintype K] [DecidableEq K] {H B C : Matrix K K ℂ}

/-- Directional derivative of the trace observable used in integration
by parts, with first and second derivatives given separately. -/
def response (H B C : Matrix K K ℂ) (k : ℕ) : ℂ :=
  trace (C * H^(2*k+1) + B * (∑ r ∈ range (2*k+1), H^(2*k-r) * B * H^r))

lemma response_deriv {f g : ℝ → Matrix K K ℂ} {t : ℝ} (hf : HasDerivAt f (g t) t)
    (hg : HasDerivAt g C t) (k : ℕ) :
    HasDerivAt (fun u => trace (g u * (f u)^(2*k+1))) (response (f t) (g t) C k) t := by
  let tr := (Matrix.traceLinearMap K ℝ ℂ).toContinuousLinearMap
  exact tr.hasFDerivAt.comp_hasDerivAt t (hg.mul (hf.pow' (2*k+1)))

lemma response_le (hh : H.IsHermitian) (hb : B.IsHermitian) (C : Matrix K K ℂ) (k : ℕ) :
    (response H B C k).re ≤ (trace (C * H^(2*k+1))).re +
      (2*(k : ℝ)+1) * (trace (B^2 * H^(2*k))).re := by
  rw [response, trace_add, Complex.add_re, Matrix.mul_sum, trace_sum, Complex.re_sum]
  apply add_le_add le_rfl
  have hu : ∑ r ∈ range (2*k+1), (trace (B * (H^(2*k-r) * B * H^r))).re ≤
      ∑ _ ∈ range (2*k+1), (trace (B^2 * H^(2*k))).re := by
    refine sum_le_sum fun r hr => ?_
    have hr' := mem_range.mp hr
    have he := word_le hh hb (r := 2*k-r) (s := r) (k := k) (by omega)
    simpa only [word, Matrix.mul_assoc] using he
  simpa only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one] using hu

lemma trace_test (hh : H.IsHermitian) {V : ℝ} (hc : C ≤ V • (1 : Matrix K K ℂ)) (k : ℕ) :
    (trace (C * H^(2*k))).re ≤ V * moment H k := by
  have ht := (Complex.nonneg_iff.mp
    (((Matrix.le_iff.mp hc).conjTranspose_mul_mul_same (H^k)).trace_nonneg)).1
  rw [(hh.pow k).eq, trace_mul_cycle, ← pow_add, ← two_mul, trace_mul_comm, sub_mul,
    smul_mul_assoc, one_mul, trace_sub, trace_smul, Complex.sub_re, Complex.real_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at ht
  exact sub_nonneg.mp ht

variable [Fintype I]

/-- Deterministic estimate for the sum of directional derivatives. -/
theorem summed_response (hh : H.IsHermitian) (B C : I → Matrix K K ℂ) {V : ℝ}
    (hb : ∀ j, (B j).IsHermitian) (hc : ∑ j, C j = -H)
    (hv : ∑ j, B j ^ 2 ≤ V • (1 : Matrix K K ℂ)) (k : ℕ) :
    ∑ j, (response H (B j) (C j) k).re ≤
      -moment H (k+1) + (2*(k : ℝ)+1) * (V * moment H k) := by
  apply le_trans (sum_le_sum (s := univ) fun j _ => response_le hh (hb j) (C j) k)
  rw [sum_add_distrib, ← Complex.re_sum, ← trace_sum, ← Matrix.sum_mul, hc, neg_mul,
    ← pow_succ', trace_neg, Complex.neg_re, ← Finset.mul_sum, ← Complex.re_sum,
    ← trace_sum, ← Matrix.sum_mul]
  have he : H^(2*k+1+1) = H^(2*(k+1)) := by congr 1
  rw [he]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (trace_test hh hv _) (by positivity))

end Moment

end Mbl.Localization.Entanglement
