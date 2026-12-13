import Kpz.Profile.ScatterGapForms
import Kpz.Profile.ScatterPairAction
import Kpz.Profile.ScatterPairStrip

/-!
# A gap from unequal widths

The two self-adjoint linear factors have scalar squares. Left
multiplication thus scales the Hilbert–Schmidt norm exactly. The
reverse triangle inequality gives a gap of half the width difference.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound

namespace Kpz.Profile.Scatter.Ward

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] {d a s t : ℕ} [NeZero d]
  {A B : Matrix ι ι ℂ} {r b : ℝ}

lemma square_norm (h : Aᴴ * A = ((r:ℂ)^2) • 1) (hr : 0 ≤ r) (M : Matrix ι ι ℂ) :
    hn (A * M) = r * hn M := by
  apply (sq_eq_sq₀ (hn_nonneg _) (mul_nonneg hr (hn_nonneg _))).mp
  rw [hn_sq, mul_pow, hn_sq, conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Mᴴ,
    h, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, trace_smul, smul_eq_mul,
    ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]

lemma separated_square {z : ℝ} (hA : Aᴴ * A = ((r:ℂ)^2) • 1)
    (hB : Bᴴ * B = ((b:ℂ)^2) • 1) (hr : 0 ≤ r) (hz : |z| + r < b) :
    IsUnit (A + B - (z:ℂ) • 1) := by
  have hi : Function.Injective (LinearMap.mulLeft ℂ (A + B - (z:ℂ) • 1)) := by
    intro M N h
    let D := M - N
    have he : (A + B - (z:ℂ) • 1) * D = 0 := by
      unfold D
      rw [Matrix.mul_sub, sub_eq_zero]
      exact h
    rw [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
      sub_eq_zero, add_comm, ← eq_sub_iff_add_eq] at he
    have ht := Gap.sub_hn ((z:ℂ) • D) (A * D)
    rw [← he, square_norm hA hr, square_norm hB (by linarith [abs_nonneg z]),
      hn_smul, Complex.norm_real, Real.norm_eq_abs, ← add_mul] at ht
    exact sub_eq_zero.mp (hn_eq_zero (le_antisymm
      (le_of_not_gt (fun hd => (mul_lt_mul_of_pos_right hz hd).not_ge ht)) (hn_nonneg _)))
  obtain ⟨U,hU⟩ := LinearMap.injective_iff_surjective.mp hi 1
  exact IsUnit.of_mul_eq_one U hU

lemma square_flatten {X : Matrix (Fin d) (Fin d) (Matrix ι ι ℂ)} (h : TwoPoint X r) :
    (flatten X)ᴴ * flatten X = ((r:ℂ)^2) • 1 := by
  rw [flatten_adjoint, twoPoint_adjoint h, ← map_mul, h.square, map_smul, map_one]

lemma unequal_unit (R : RectangleModule ι d a s) (S : RectangleModule κ d a t)
    (ha : a < d) (hst : s < t) {z : ℝ} (hz : |z| < 1/2) :
    IsUnit (flatten (diagonalAction R.centered S.centered) - (z:ℂ) • 1) := by
  rw [diagonalAction, map_add]
  apply separated_square
    (square_flatten (extend_quadratic (R.centered_quadratic ha.le) _ conjTranspose_auxHom))
    (square_flatten (extend_quadratic (S.centered_quadratic ha.le) _ conjTranspose_siteHom))
  · unfold RectangleModule.halfWidth
    positivity
  have h : (s:ℝ)+1 ≤ t := by exact_mod_cast hst
  unfold RectangleModule.halfWidth
  linarith

end Kpz.Profile.Scatter.Ward
