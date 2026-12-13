module

public import Mbl.TraceBasis.Errors

/-!
# Error under a change of basis

The optimal loss of a measurement on a unitary basis controls
its trace defect. Replacing the basis incurs an additional cost
controlled by the mean square displacement of its columns.
-/

@[expose] public section

noncomputable section

namespace Mbl.TraceBasis

open Finset Matrix Mbl.Memory
open scoped ComplexOrder MatrixOrder

variable {K I : Type*} [Fintype K] [DecidableEq K]
    {A : I → Matrix K K ℂ} {U V : Matrix K K ℂ}

/-- Positivity of the complementary quadratic form gives a bound
on each column separately. -/
lemma quadratic_bound (X Y : Matrix K K ℂ) {B : Matrix K K ℂ}
    {a b : ℝ} (ha : 0 ≤ a) (hb₀ : 0 ≤ b)
    (hb : 0 ≤ B) (hb' : B ≤ 1) (j : K) :
    a * b * (coords (X + Y) B j j).re ≤
      b * (a + b) * (coords X B j j).re + a * (a + b) * ((star Y * Y) j j).re := by
  have hl := diagonal_le (coords_mono (b • X - a • Y) hb) j
  have hr := diagonal_le (coords_mono Y hb') j
  simp only [coords, star_add, star_sub, mul_add, add_mul, mul_sub, sub_mul, mul_one,
    mul_zero, zero_mul, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply,
    star_smul, star_trivial, smul_mul_assoc, mul_smul_comm, Matrix.smul_apply,
    Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.add_re, Complex.sub_re, Complex.zero_re] at hl hr ⊢
  linarith only [hl, mul_le_mul_of_nonneg_left hr (show 0 ≤ a * (a + b) by positivity)]

namespace Measurement

variable (h : Measurement A) (hu : U ∈ unitary (Matrix K K ℂ))
    (hv : V ∈ unitary (Matrix K K ℂ))

include h hu in
theorem defect_le_error : loss A A ≤ 2 * basisError A U := by
  classical
  obtain ⟨l, hl⟩ := h.optimal_labels hu
  have hp := partition_projective hu l
  have hc := h.compare hp hp
  rw [hp.loss_self, ← hl] at hc
  linarith

include h hu hv in
theorem change_column {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (j : K) :
    a * b * columnError A U j ≤ b * (a + b) * columnError A V j +
      a * (a + b) * ((star (U - V) * (U - V)) j j).re := by
  obtain ⟨i, hi⟩ := h.optimal_outcome hv j
  have hc := quadratic_bound V (U - V) ha hb (sub_nonneg.mpr (h.le_one i))
    (sub_le_self _ (h.positive i).nonneg) j
  rw [add_sub_cancel, coords_sub, coords_one hu, coords_sub, coords_one hv] at hc
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re] at hc
  rw [hi]
  exact (mul_le_mul_of_nonneg_left (h.columnError_le hu i j) (mul_nonneg ha hb)).trans hc

include h hu hv in
/-- Weighted comparison of the optimal label error on two bases. -/
theorem weighted_change {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * b * basisError A U ≤ b * (a + b) * basisError A V + a * (a + b) * hsSq (U - V) := by
  simp only [basisError, hsSq, trace, Complex.re_sum, ← mul_div_assoc, ← add_div, Finset.mul_sum,
    ← sum_add_distrib]
  exact div_le_div_of_nonneg_right (sum_le_sum fun j _ => h.change_column hu hv ha hb j)
    (Nat.cast_nonneg _)

include h hu hv in
/-- A change of basis costs at most a dimension-independent multiple
of the old error and the mean squared displacement. -/
theorem change_basis : basisError A U ≤ 2 * (basisError A V + hsSq (U - V)) := by
  linarith only [h.weighted_change hu hv zero_le_one zero_le_one]

end Measurement

end Mbl.TraceBasis
