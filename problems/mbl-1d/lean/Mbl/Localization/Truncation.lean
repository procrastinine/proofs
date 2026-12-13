module

public import Mbl.Localization.Majorana

/-!
# Truncating a mode without changing its spin spectrum

Restricting a normalized wave function to a region and normalizing
again gives an exact spin in that region. Its operator-norm distance
from the original signed occupation is at most four times the sum
of absolute amplitudes outside the region.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Finset

variable {I B : Type*} [DecidableEq I] [Fintype I] [CStarAlgebra B]
    {u : I → ℝ} {i : I} {S : Finset I}

/-- Normalized restriction of a real unit vector to any region carrying
nonzero mass. -/
theorem exists_truncation (hu : ∑ j, u j ^ 2 = 1) (hi : i ∈ S) (hc : 0 < |u i|) :
    ∃ v : I → ℝ, (∑ j, v j ^ 2 = 1) ∧ (∀ j, j ∉ S → v j = 0) ∧
      (∑ j, (u - v) j ^ 2) ≤ (2 * ∑ j ∈ Finset.univ \ S, |u j|) ^ 2 := by
  let r := Real.sqrt (∑ j ∈ S, u j ^ 2)
  have hpos : 0 < ∑ j ∈ S, u j ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_pos hc) ((sq_abs (u i)).le.trans
      (Finset.single_le_sum (fun j _ => sq_nonneg (u j)) hi))
  have hr : 0 < r := Real.sqrt_pos.mpr hpos
  have he : r ^ 2 = ∑ j ∈ S, u j ^ 2 := Real.sq_sqrt hpos.le
  have hm : ∑ j ∈ Finset.univ \ S, u j ^ 2 = 1 - r ^ 2 := by
    rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ _), hu, he]
  have h₁ : r ^ 2 ≤ 1 := he.le.trans
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
      sq_nonneg _).trans_eq hu)
  have ht := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ \ S)
    (fun j _ => abs_nonneg (u j))
  simp only [sq_abs, hm] at ht
  let v := fun j => if j ∈ S then u j / r else 0
  have hv : ∑ j, v j ^ 2 = 1 := by
    simp only [v, ite_pow, div_pow, zero_pow (by decide : 2 ≠ 0), ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_div, ← he]
    exact div_self (by positivity)
  have he' : ∑ j, u j * v j = r := by
    simp only [v, mul_ite, mul_zero, ← mul_div_assoc, ← sq, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_div, ← he]
    exact (div_eq_iff hr.ne').mpr (sq r)
  refine ⟨v, hv, fun j hj => by simp [v, hj], ?_⟩
  simp only [Pi.sub_apply, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, hu, hv,
    mul_assoc, ← Finset.mul_sum, he']
  have h₁' : r ≤ 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h₁' hr.le]

namespace CAR

/-- A normalized wave function gives a one-mode representation. -/
def single (F : CAR I B) (u : I → ℝ) (hu : ∑ i, u i ^ 2 = 1) : CAR Unit B where
  c _ := F.wave u
  anti _ _ := by rw [F.wave_square_zero, zero_add]
  mixed a b := by
    rw [F.wave_mixed_self, hu, one_smul, ite_eq_left (Subsingleton.elim a b)]

/-- Every mode with nonzero mass in a region has a nearby normalized
mode supported entirely in it. -/
theorem truncate_spin (F : CAR I B) (hu : ∑ j, u j ^ 2 = 1)
    (hi : i ∈ S) (hc : 0 < |u i|) :
    ∃ v : I → ℝ, (∑ j, v j ^ 2 = 1) ∧ (∀ j, j ∉ S → v j = 0) ∧
      ‖charge (F.wave u) - charge (F.wave v)‖ ≤ 4 * ∑ j ∈ Finset.univ \ S, |u j| := by
  obtain ⟨v, hv, hs, hd⟩ := exists_truncation hu hi hc
  exact ⟨v, hv, hs, (F.spin_distance hu hv (by positivity) hd).trans_eq (by ring)⟩

end CAR

end Mbl.Localization
