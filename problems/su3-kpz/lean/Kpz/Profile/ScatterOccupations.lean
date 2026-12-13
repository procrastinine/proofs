import Kpz.Profile.ScatterCreation
import Kpz.Profile.ScatterCentral

/-!
# Occupation bounds for each individual color

The two orders of the sum of squares of the generators give
different identities. One forces every occupation to be nonnegative,
and in the other the diagonal square alone gives an upper bound by
the width of the rectangle.
-/

noncomputable section

open Matrix Finset Set Kpz.Lax
open scoped ComplexOrder

namespace Kpz.Profile.Scatter.RectangleModule

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d a s : ℕ}
  (R : RectangleModule ι d a s)

lemma row_squares (ha : a ≤ d) (i : Fin d) :
    ∑ j, R.X i j * R.X j i =
      ((s : ℂ) - a) • R.X i i + ((a : ℂ) * s) • 1 := by
  rw [← Matrix.mul_apply, R.square ha, Matrix.add_apply, Matrix.smul_apply,
    Matrix.smul_apply, Matrix.one_apply_eq]

lemma column_squares (ha : a ≤ d) (i : Fin d) :
    ∑ j, R.X j i * R.X i j = ((s : ℂ) - a + d) • R.X i i := by
  have he (j) : R.X j i * R.X i j = R.X i i - R.X j j + R.X i j * R.X j i := by
    have h := R.bracket j i i j
    rw [ite_eq_left rfl, ite_eq_left rfl] at h
    exact sub_eq_iff_eq_add.mp h
  simp_rw [he]
  rw [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    R.sum_diagonal ha, R.row_squares ha, ← Nat.cast_smul_eq_nsmul ℂ]
  module

lemma test_squares (i j : Fin d) (v : ι → ℂ) :
    0 ≤ star v ⬝ᵥ (R.X i j * R.X j i) *ᵥ v := by
  rw [← mulVec_mulVec, ← R.toPrimitive.star_entry j i, ← dot_mulVec_conj]
  exact dotProduct_star_self_nonneg _

lemma occupation_lower (ha : a < d) (i : Fin d) {v : ι → ℂ} (hv : v ≠ 0)
    {r : ℝ} (hr : R.X i i *ᵥ v = (r : ℂ) • v) : 0 ≤ r := by
  have h : 0 ≤ star v ⬝ᵥ (∑ j, R.X j i * R.X i j) *ᵥ v := by
    rw [sum_mulVec, dotProduct_sum]
    exact sum_nonneg fun j _ => R.test_squares j i v
  rw [R.column_squares ha.le, smul_mulVec, hr, smul_smul, dotProduct_smul, smul_eq_mul] at h
  have h₁ := (Complex.nonneg_iff.mp h).1
  have h₂ := (Complex.pos_iff.mp (dotProduct_star_self_pos_iff.mpr hv)).1
  have h₃ : 0 < (s : ℝ) - a + d := by
    linarith [show (a : ℝ) < d by exact_mod_cast ha, Nat.cast_nonneg (α := ℝ) s]
  simp at h₁
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_left h₁ h₂) h₃

lemma occupation_upper (ha : a ≤ d) (i : Fin d) {v : ι → ℂ} (hv : v ≠ 0)
    {r : ℝ} (hr : R.X i i *ᵥ v = (r : ℂ) • v) : r ≤ s := by
  have h : star v ⬝ᵥ (R.X i i * R.X i i) *ᵥ v ≤
      star v ⬝ᵥ (∑ j, R.X i j * R.X j i) *ᵥ v := by
    rw [sum_mulVec, dotProduct_sum]
    exact single_le_sum (f := fun j => star v ⬝ᵥ (R.X i j * R.X j i) *ᵥ v)
      (fun j _ => R.test_squares i j v) (mem_univ i)
  rw [R.row_squares ha, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec,
    hr, mulVec_smul, hr, smul_smul, smul_smul, dotProduct_add, dotProduct_smul,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h
  have h₁ := (Complex.le_def.mp h).1
  have h₂ := (Complex.pos_iff.mp (dotProduct_star_self_pos_iff.mpr hv)).1
  simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im,
    zero_mul, mul_zero, add_zero, sub_zero] at h₁
  have h₃ : r * r ≤ (s - (a : ℝ)) * r + a * s :=
    le_of_mul_le_mul_right (by rw [add_mul]; exact h₁) h₂
  by_contra! h₄
  nlinarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) s]

end Kpz.Profile.Scatter.RectangleModule
