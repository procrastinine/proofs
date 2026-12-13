import Kpz.Profile.ScatterWardIdentity
import Kpz.Profile.ScatterGapAverage

/-!
# The resolvent on the imaginary axis

At purely imaginary arguments the opposite resolvent is its
adjoint. The second-moment identity is then a positive equality
for the Hilbert–Schmidt norm of the partial trace.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.Lax Kpz.CurrentBound

namespace Kpz.Profile.Scatter.Ward

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {d : ℕ} [NeZero d]
  {Z Y R : Tensor ι d} {α δ y J : ℝ}

def imag (J : ℝ) : ℂ := J * Complex.I

lemma imag_star (J : ℝ) : star (imag J) = -imag J := by
  simp [imag]

lemma imag_sq (J : ℝ) : imag J ^ 2 = -((J:ℂ)^2) := by
  rw [imag, mul_pow, Complex.I_sq, mul_neg_one]

lemma imag_norm (J : ℝ) : ‖imag J‖ = |J| := by
  rw [imag, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

lemma imaginary_unit (hZ : Zᴴ = Z) (hJ : 0 < J) : IsUnit (Z - imag J • 1) := by
  have hh : (flatten Z).IsHermitian := by rw [Matrix.IsHermitian, flatten_adjoint, hZ]
  rw [← MulEquiv.isUnit_map flatten, map_sub, map_smul, map_one, IsUnit.sub_iff,
    ← Algebra.algebraMap_eq_smul_one, ← spectrum.notMem_iff, hh.spectrum_eq_image_range]
  rintro ⟨u,_,hu⟩
  have he := congrArg Complex.im (show (u:ℂ) = imag J from hu)
  simp only [Complex.ofReal_im, imag, Complex.mul_I_im, Complex.ofReal_re] at he
  exact hJ.ne' he.symm

lemma imaginary_exists (hZ : Zᴴ = Z) (hJ : 0 < J) :
    ∃ R, Resolvent Z R (imag J) := by
  have hu := imaginary_unit hZ hJ
  exact ⟨Ring.inverse _, Ring.inverse_mul_cancel _ hu, Ring.mul_inverse_cancel _ hu⟩

lemma Resolvent.starred (h : Resolvent Z R (imag J)) (hZ : Zᴴ = Z) :
    Resolvent Z Rᴴ (-imag J) := by
  have hl := congrArg Matrix.conjTranspose h.left
  have hr := congrArg Matrix.conjTranspose h.right
  simp only [conjTranspose_mul, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
    imag_star, hZ] at hl hr
  exact ⟨hr, hl⟩

lemma trace_star (R : Tensor ι d) : trace Rᴴ = (trace R)ᴴ := by
  simp only [trace, diag_apply, conjTranspose_sum, conjTranspose_apply]
  rfl

theorem Pair.imaginary_identity (p : Pair Z Y α δ y) (h : Resolvent Z R (imag J))
    (hZ : Zᴴ = Z) :
    (J^2*(J^2+α)+δ^2) * hn (trace R)^2 =
      (y^2+J^2*d^2) * (Fintype.card ι : ℝ) := by
  have he := p.identity h (h.starred hZ)
  rw [trace_star, trace_mul_comm, imag_sq,
    show -((J:ℂ)^2) * (-((J:ℂ)^2) - (α:ℂ)) + (δ:ℂ)^2 =
      ((J^2*(J^2+α)+δ^2 : ℝ) : ℂ) by push_cast; ring,
    show (y:ℂ)^2 - -((J:ℂ)^2) * (d:ℂ)^2 = ((y^2+J^2*d^2 : ℝ) : ℂ) by push_cast; ring] at he
  rw [hn_sq]
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re,
    zero_mul, sub_zero] using congrArg Complex.re he

lemma Resolvent.partial_bound (h : Resolvent Z R (imag J)) (hZ : Zᴴ = Z) :
    J^2 * hn (trace (R * Rᴴ))^2 ≤ hn (trace R)^2 := by
  have h₀ := h.starred hZ
  have ht := resolvent_sub (z := -imag J) h₀
    (show Resolvent Z R (- -imag J) by rwa [neg_neg])
  have he := congrArg trace ht
  rw [trace_smul, trace_sub, trace_star] at he
  have hb := hn_add_le (trace R)ᴴ (-(trace R))
  rw [hn_neg, hn_adjoint, ← sub_eq_add_neg, ← he, hn_smul, norm_mul, Complex.norm_ofNat,
    norm_neg, imag_norm] at hb
  rw [← sq_abs J, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (hn_nonneg _)) (by linarith) 2

end Kpz.Profile.Scatter.Ward
