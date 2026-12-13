module

public import Mbl.Probability.Packet

/-!
# Visibility of approximate eigenstates

Two unit vectors at the same energy are distinguished when their
expectations differ by at least z. Each may have residual up to w.
-/

@[expose] public section
noncomputable section

open Matrix

namespace Mbl.Probability

open Packet

variable {ι : Type*} [Fintype ι] {H T : Matrix ι ι ℂ} {w z : ℝ}

/-- An approximate pair at a common energy, with a difference of
expectations detected by T. The vectors need not be orthogonal. -/
def QuasiVisible (H T : Matrix ι ι ℂ) (w z : ℝ) : Prop :=
  ∃ (e : ℝ) (x y : ι → ℂ), size x = 1 ∧ size y = 1 ∧
    size (H *ᵥ x - (e : ℂ) • x) ≤ w ∧ size (H *ᵥ y - (e : ℂ) • y) ≤ w ∧
    z ≤ ‖elem x T x - elem y T y‖

namespace Packet

def normalized (y : ι → ℂ) : ι → ℂ := (size y : ℂ)⁻¹ • y

lemma size_normalized {y : ι → ℂ} (hy : y ≠ 0) : size (normalized y) = 1 := by
  rw [normalized, size_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (size_nonneg _), inv_mul_cancel₀ (size_pos hy).ne']

lemma normalized_residual {e : ℝ} {y : ι → ℂ} (hy : y ≠ 0)
    (hr : size (H *ᵥ y - (e : ℂ) • y) ≤ w * size y) :
    size (H *ᵥ normalized y - (e : ℂ) • normalized y) ≤ w := by
  rw [normalized, mulVec_smul, smul_comm (e : ℂ), ← smul_sub, size_smul,
    norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (size_nonneg _),
    inv_mul_le_iff₀ (size_pos hy), mul_comm]
  exact hr

lemma normalized_elem (T : Matrix ι ι ℂ) (y : ι → ℂ) :
    (elem (normalized y) T (normalized y)).re = (elem y T y).re / size y ^ 2 := by
  have h : elem (normalized y) T (normalized y) = elem y T y / ((size y ^ 2 : ℝ) : ℂ) := by
    simp only [elem, normalized, star_smul, Complex.star_def, map_inv₀,
      Complex.conj_ofReal, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      Complex.ofReal_pow, div_eq_mul_inv, ← inv_pow]
    ring
  rw [h, Complex.div_ofReal_re]

theorem quasi_ratio_two (hv : ¬ QuasiVisible H T w z) (e : ℝ) (x y : ι → ℂ)
    (hx : x ≠ 0) (hy : y ≠ 0)
    (hrx : size (H *ᵥ x - (e : ℂ) • x) ≤ w * size x)
    (hry : size (H *ᵥ y - (e : ℂ) • y) ≤ w * size y) :
    |(elem y T y).re / size y ^ 2 - (elem x T x).re / size x ^ 2| < z := by
  rw [← normalized_elem, ← normalized_elem, ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans_lt (lt_of_not_ge ?_)
  exact fun h => hv ⟨e, normalized y, normalized x, size_normalized hy, size_normalized hx,
    normalized_residual hy hry, normalized_residual hx hrx, h⟩

theorem quasi_ratio (hv : ¬ QuasiVisible H T w z) (e : ℝ) (x y : ι → ℂ)
    (hx : size x = 1) (hy : y ≠ 0)
    (hrx : size (H *ᵥ x - (e : ℂ) • x) ≤ w)
    (hry : size (H *ᵥ y - (e : ℂ) • y) ≤ w * size y) :
    |(elem y T y).re / size y ^ 2 - (elem x T x).re| < z := by
  rw [← normalized_elem, ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans_lt (lt_of_not_ge ?_)
  exact fun h => hv ⟨e, normalized y, x, size_normalized hy, hx, normalized_residual hy hry,
    hrx, h⟩

end Packet

end Mbl.Probability
