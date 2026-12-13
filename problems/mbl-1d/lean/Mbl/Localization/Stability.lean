module

public import Mbl.Localization.MinorInverse
public import Mbl.Localization.Assignment

/-!
# Stability with respect to distant boundary conditions

Two modes concentrated at the same site have substantial overlap on any
set containing the center. Small residuals on this common set force their
energies close. A linear combination that vanishes at the center then
has a small residual on the set with the center deleted. Separation from
that deleted spectrum bounds the difference of the two modes up to sign.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Matrix Finset

variable {I : Type*} [DecidableEq I] [Fintype I] {i : I} {S : Finset I}
    {A B : Matrix I I ℝ} {x u v : I → ℝ} {z w η δ : ℝ}

/-- A unit mode concentrated in absolute amplitude at a single site. -/
structure Concentrated (i : I) (u : I → ℝ) : Prop where
  unit : ∑ k, u k ^ 2 = 1
  center : 1 / 2 ≤ |u i|
  small : ∑ k ∈ Finset.univ.erase i, |u k| ≤ 1 / 8

theorem Modes.concentrated (U : Modes A) (h : U.leakage i ≤ 1 / 8) :
    Concentrated i (U.entry (U.assignment i)) := by
  have hl : U.leakage i < 1 := by linarith
  have he := U.assigned i hl
  exact ⟨U.row_sum _, (he.center hl).le, he.tail_le.trans h⟩

namespace Concentrated

theorem amplitude (h : Concentrated i u) (k : I) : |u k| ≤ 1 := by
  rw [abs_le_one_iff_mul_self_le_one, ← sq]
  exact (Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ k)).trans_eq h.unit

theorem sum_le (h : Concentrated i u) (S : Finset I) : ∑ j ∈ S, |u j| ≤ 2 := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => abs_nonneg _)).trans ?_
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  linarith [h.small, h.amplitude i]

/-- The restricted overlap cannot vanish, regardless of the signs
chosen for the two eigenvectors. -/
theorem overlap (h : Concentrated i u) (h' : Concentrated i v) (hi : i ∈ S) :
    1 / 8 ≤ |∑ k ∈ S, u k * v k| := by
  have ht : |∑ k ∈ S.erase i, u k * v k| ≤ 1 / 8 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ k ∈ S.erase i, |u k| := Finset.sum_le_sum fun k _ => by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left (h'.amplitude k) (abs_nonneg _)).trans_eq (mul_one _)
      _ ≤ _ := (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.erase_subset_erase i (Finset.subset_univ _))
        (fun _ _ _ => abs_nonneg _)).trans h.small
  have hc : 1 / 4 ≤ |u i * v i| := by
    rw [abs_mul]
    nlinarith [h.center, h'.center]
  have hh := abs_sub (∑ k ∈ S, u k * v k) (∑ k ∈ S.erase i, u k * v k)
  rw [Finset.sum_erase_eq_sub hi, sub_sub_cancel] at hh
  rw [Finset.sum_erase_eq_sub hi] at ht
  linarith

theorem energy_close (hu : Concentrated i u) (hv : Concentrated i v) (hi : i ∈ S)
    (ha : A.IsHermitian) (hη : 0 ≤ η) (he : Approximate A S x z u η)
    (he' : Approximate A S x w v η) : |w - z| ≤ 32 * η := by
  have h := he.compare ha hη he' (hu.sum_le S) (hv.sum_le S)
  simp only [sub_self, zero_add, ← Finset.mul_sum, abs_mul] at h
  linarith [mul_le_mul_of_nonneg_left (hu.overlap hv hi) (abs_nonneg (w - z))]

end Concentrated

/-- This comparison vector vanishes at the center. -/
def difference (i : I) (u v : I → ℝ) (k : I) := u i * v k - v i * u k

omit [DecidableEq I] [Fintype I] in
@[simp] theorem difference_self (i : I) (u v : I → ℝ) : difference i u v i = 0 := by
  simp [difference, mul_comm]

omit [Fintype I] in
theorem residual_difference (hi : i ∈ S) (A : Matrix I I ℝ) (x u v : I → ℝ) (z : ℝ)
    (k : I) : residual A (S.erase i) x z (difference i u v) k =
      u i * residual A S x z v k - v i * residual A S x z u k := by
  rw [residual, Finset.sum_erase_eq_sub hi, difference_self, mul_zero, sub_zero,
    residual, residual]
  simp only [difference, mul_sub, Finset.sum_sub_distrib]
  simp_rw [mul_left_comm (A k _) (u i), mul_left_comm (A k _) (v i), ← Finset.mul_sum]
  ring

theorem difference_defect (hu : Concentrated i u) (hv : Concentrated i v)
    (hi : i ∈ S) (ha : A.IsHermitian) (hη : 0 ≤ η)
    (he : Approximate A S x z u η) (he' : Approximate A S x w v η) :
    Approximate A (S.erase i) x z (difference i u v) (34 * η) := by
  have hw := hu.energy_close hv hi ha hη he he'
  have hr := he'.change hw hv.amplitude
  intro k hk
  have hk' := (Finset.mem_erase.mp hk).2
  rw [residual_difference hi]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  refine (add_le_add (mul_le_mul (hu.amplitude i) (hr k hk') (abs_nonneg _) zero_le_one)
    (mul_le_mul (hv.amplitude i) (he k hk') (abs_nonneg _) zero_le_one)).trans_eq ?_
  ring

/-- Quantitative stability of the mode, including its exterior tail. -/
theorem difference_bound (hu : Concentrated i u) (hv : Concentrated i v)
    (hi : i ∈ S) (ha : A.IsHermitian) (hη : 0 ≤ η) (hδ : η ≤ δ) (hδ' : δ ≤ 1)
    (he : Approximate A S x z u η) (he' : Approximate A S x w v η)
    (htu : ∑ k ∈ Finset.univ \ S, |u k| ≤ η)
    (htv : ∑ k ∈ Finset.univ \ S, |v k| ≤ η)
    (hn : ¬ NearMinor A S i (2 * δ) x) :
    δ * (∑ k, |difference i u v k|) ≤ (34 * S.card + 2) * η := by
  have hg := he.separated hδ hu.center (hu.sum_le S) hu.amplitude hn
  have hr := difference_defect hu hv hi ha hη he he'
  have hb := inverse_sum ha (hη.trans hδ) (by positivity) hg hr
  rw [Finset.sum_erase_eq_sub hi, difference_self, abs_zero, sub_zero] at hb
  have hc : ((S.erase i).card : ℝ) ≤ S.card := by exact_mod_cast (Finset.card_erase_le : (S.erase i).card ≤ S.card)
  have hout : (∑ k ∈ Finset.univ \ S, |difference i u v k|) ≤ 2 * η := by
    calc
      _ ≤ ∑ k ∈ Finset.univ \ S, (|v k| + |u k|) := by
        refine Finset.sum_le_sum fun k _ => (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul]
        exact add_le_add
          ((mul_le_mul_of_nonneg_right (hu.amplitude i) (abs_nonneg _)).trans_eq (one_mul _))
          ((mul_le_mul_of_nonneg_right (hv.amplitude i) (abs_nonneg _)).trans_eq (one_mul _))
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, two_mul]
        exact add_le_add htv htu
  have ho := mul_le_mul hδ' hout (by positivity) zero_le_one
  rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ _)] at ho
  linarith [mul_le_mul_of_nonneg_right hc hη]

end Mbl.Localization
