module

public import Mbl.Localization.Heavy.NearSpectra

/-!
# A uniform operator-norm bound on the mixing of nearby energy levels

Once the two energy lists have been put in correspondence, divide the
mixed residual by the cross differences away from the diagonal. The
inverse-square row estimate gives a bound independent of dimension.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization.Heavy

open Matrix Finset Mbl.Memory
open scoped Matrix.Norms.L2Operator ComplexConjugate Topology


variable {I : Type*} [Fintype I] [DecidableEq I] {E F : I → ℝ}
    {W : Matrix I I ℂ} {δ η : ℝ}

omit [Fintype I] [DecidableEq I] in
lemma cross_lower (hd : ∀ i j, i ≠ j → δ ≤ |E i - E j|)
    (hf : ∀ i, |E i - F i| ≤ η) {i j : I} (hne : i ≠ j) :
    δ - η ≤ |E i - F j| := by
  have hh := abs_sub_le (E i) (F j) (E j)
  rw [abs_sub_comm (F j)] at hh
  linarith [hd _ _ hne, hf j]

/-- Set the diagonal to zero before dividing across the two spectra. -/
def reciprocal (E F : I → ℝ) (i j : I) :=
  if i = j then (0:ℂ) else (((E i - F j : ℝ) : ℂ))⁻¹

lemma reciprocal_bound (hd : ∀ i j, i ≠ j → δ ≤ |E i - E j|)
    (hη : 0 ≤ η) (he : η < δ) (hf : ∀ i, |E i - F i| ≤ η) (i : I) :
    ∑ j, ‖reciprocal E F i j‖^2 ≤ (2/(δ-η))^2 := by
  have hδ := hη.trans_lt he
  refine inverse_row hd hδ (sub_pos.mpr he) i (fun j => ?_)
  by_cases hn : i = j
  · subst j
    simp [reciprocal]
  have hg := hd i j hn
  have hh := abs_sub_le (E i) (F j) (E j)
  rw [abs_sub_comm (F j)] at hh
  rw [reciprocal, ite_eq_right hn, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    ← div_eq_mul_inv, div_le_div_iff₀ ((sub_pos.mpr he).trans_le (cross_lower hd hf hn))
      (hδ.trans_le hg)]
  have hk : |E i - E j| ≤ |E i - F j| + η := hh.trans (add_le_add le_rfl (hf j))
  linarith [mul_le_mul_of_nonneg_left hk hδ.le, mul_le_mul_of_nonneg_left hg hη]

/-- The off-diagonal part of the change of basis is small in operator
norm. The gap of the reference levels alone suffices. -/
theorem off_diagonal (hd : ∀ i j, i ≠ j → δ ≤ |E i - E j|)
    (he : η < δ) (hf : ∀ i, |E i - F i| ≤ η)
    (hr : ‖realDiag E * W - W * realDiag F‖ ≤ η) :
    ‖W - diagonal (diag W)‖ ≤ (2 / (δ-η))*η := by
  have hη := (norm_nonneg _).trans hr
  have hβ := sub_pos.mpr he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hr (show 0 ≤ 2 / (δ-η) by positivity))
  refine Grain.schur_by_columns id (s := univ) (fun _ => mem_univ _) (reciprocal E F)
    (fun i j => ?_) (by positivity) (reciprocal_bound hd hη he hf)
  rw [Matrix.sub_apply, id_eq, residual_entry]
  by_cases hn : i = j
  · subst j
    simp [reciprocal]
  have hz : (E i - F j) ≠ 0 :=
    abs_pos.mp (hβ.trans_le (cross_lower hd hf hn))
  rw [diagonal_apply_ne _ hn, sub_zero, reciprocal, ite_eq_right hn,
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hz)]

end Mbl.Localization.Heavy
