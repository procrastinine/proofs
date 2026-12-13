module

public import Mbl.Localization.Anderson

/-!
# A localized mode at a specified site

The off-site sum of eigenfunction correlators is a weighted mean of
ratios of the tail of each mode to its amplitude at the center. A mode
whose ratio does not exceed this mean has almost its entire mass at
the center when the sum is small. This selection does not assume
simplicity of the spectrum.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Finset

namespace Modes

variable {I : Type*} [DecidableEq I] [Fintype I] {H : Matrix I I ℝ} (U : Modes H)

/-- Total absolute amplitude away from the designated center. -/
def tail (i a : I) : ℝ := ∑ j ∈ Finset.univ.erase i, |U.entry a j|

/-- A mode whose off-site amplitude is small relative to its central amplitude. -/
def Dominant (i a : I) : Prop := U.tail i a ≤ U.leakage i * |U.entry a i|

theorem row_sum (a : I) : ∑ i, U.entry a i ^ 2 = 1 := by
  simpa only [sq, ite_true] using U.orthogonal a a

theorem abs_entry_le_one (a i : I) : |U.entry a i| ≤ 1 := by
  rw [abs_le_one_iff_mul_self_le_one, ← sq]
  exact (Finset.single_le_sum (fun j _ => sq_nonneg (U.entry a j))
    (Finset.mem_univ i)).trans_eq (U.row_sum a)

theorem term_le_overlap (a i j : I) : |U.entry a i| * |U.entry a j| ≤ U.overlap i j :=
  Finset.single_le_sum (fun b _ => mul_nonneg (abs_nonneg (U.entry b i))
    (abs_nonneg (U.entry b j))) (Finset.mem_univ a)

/-- At least one mode realizes the bound, for every center. -/
theorem exists_dominant (i : I) : ∃ a, U.Dominant i a := by
  by_contra! hn
  have h (a : I) : U.leakage i * |U.entry a i| < U.tail i a := lt_of_not_ge (hn a)
  have hnz := (U.square_sum i).trans_ne (one_ne_zero : (1 : ℝ) ≠ 0)
  obtain ⟨a, ha, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
  have hpos : 0 < |U.entry a i| := abs_pos.mpr fun h => he (by simp [h])
  have hlt := Finset.sum_lt_sum (s := Finset.univ)
    (fun b _ => mul_le_mul_of_nonneg_right (h b).le (abs_nonneg (U.entry b i)))
    ⟨a, ha, mul_lt_mul_of_pos_right (h a) hpos⟩
  simp only [mul_assoc, ← sq, sq_abs, ← Finset.mul_sum, U.square_sum, mul_one] at hlt
  apply (lt_irrefl (U.leakage i)) (hlt.trans_eq ?_)
  simp only [tail, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [leakage, overlap, mul_comm]

variable {U} {i a : I}

theorem Dominant.tail_le (h : U.Dominant i a) : U.tail i a ≤ U.leakage i :=
  h.trans ((mul_le_mul_of_nonneg_left (U.abs_entry_le_one _ _) (U.leakage_nonneg i)).trans_eq
    (mul_one _))

/-- The norm of a mode controls the mass at its center. -/
theorem Dominant.mass (h : U.Dominant i a) :
    1 - U.entry a i ^ 2 ≤ U.leakage i ^ 2 * U.entry a i ^ 2 := by
  have ht : 0 ≤ U.tail i a := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have he := (Finset.sum_sq_le_sq_sum_of_nonneg
    (s := Finset.univ.erase i) (fun j _ => abs_nonneg (U.entry a j))).trans
    (pow_le_pow_left₀ ht h 2)
  simp only [sq_abs, mul_pow] at he
  have hm := (Finset.sum_erase_add Finset.univ (fun j => U.entry a j ^ 2)
    (Finset.mem_univ i)).trans (U.row_sum a)
  exact (sub_eq_of_eq_add hm.symm).le.trans he

/-- A Euclidean bound for the mode's distance from a signed site vector. -/
theorem Dominant.distance (h : U.Dominant i a) :
    2 - 2 * |U.entry a i| ≤ U.leakage i ^ 2 := by
  have h₀ := abs_nonneg (U.entry a i)
  have h₁ := U.abs_entry_le_one a i
  have hs : 2 * U.entry a i ^ 2 ≤ 1 + |U.entry a i| := by nlinarith [sq_abs (U.entry a i)]
  have hm := mul_le_mul_of_nonneg_left hs (sq_nonneg (U.leakage i))
  apply le_of_mul_le_mul_right _ (show 0 < 1 + |U.entry a i| by positivity)
  nlinarith [h.mass, sq_abs (U.entry a i)]

theorem Dominant.majority (h : U.Dominant i a) (hl : U.leakage i < 1) :
    1 / 2 < U.entry a i ^ 2 := by
  have ht : U.leakage i ^ 2 < 1 := by nlinarith [U.leakage_nonneg i]
  by_contra! hn
  nlinarith [h.mass, mul_le_mul_of_nonneg_left hn (sq_nonneg (U.leakage i))]

theorem Dominant.center (h : U.Dominant i a) (hl : U.leakage i < 1) :
    1 / 2 < |U.entry a i| := by
  linarith [h.distance, show U.leakage i ^ 2 < 1 by nlinarith [U.leakage_nonneg i]]

/-- All other entries of a dominant mode inherit decay from the correlator. -/
theorem Dominant.pointwise (h : U.Dominant i a) (hl : U.leakage i < 1) (j : I) :
    |U.entry a j| ≤ 2 * U.overlap i j := by
  nlinarith [U.term_le_overlap a i j, mul_le_mul_of_nonneg_right (h.center hl).le
    (abs_nonneg (U.entry a j))]

end Modes

end Mbl.Localization
