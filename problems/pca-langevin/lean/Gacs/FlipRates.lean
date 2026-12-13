import Gacs.WeightedFlow

/-!
# Weights for the sectors of a measured spin system

Each of the `I` spin flips has its own independent coordinate in
the set of differences between the left and right spin strings.
A single Hamiltonian multiplication toggles one such coordinate.
The first discrepancy is killed at rate `r`. Multiple discrepancies
are killed at least at the rate given by their number.
-/

open Finset

noncomputable section

namespace Gacs.Readout

variable {I : Type*} [DecidableEq I] {h r : ℝ}

def toggle (i : I) (A : Finset I) : Finset I := if i ∈ A then A.erase i else insert i A

@[simp] theorem toggle_empty (i : I) : toggle i ∅ = {i} := by simp [toggle]

@[simp] theorem toggle_singleton_self (i : I) : toggle i {i} = ∅ := by simp [toggle]

theorem toggle_singleton {i j : I} (h : j ≠ i) : toggle j {i} = {j,i} := by
  simp [toggle,h]

def weight (h r : ℝ) (A : Finset I) : ℝ := if A = ∅ then 1 else (4*h)^A.card / r

@[simp] theorem weight_empty (h r : ℝ) : weight h r (∅ : Finset I) = 1 := by simp [weight]

@[simp] theorem weight_singleton (h r : ℝ) (i : I) : weight h r {i} = 4*h/r := by
  simp [weight]

theorem weight_pair (h r : ℝ) {i j : I} (he : j ≠ i) :
    weight h r {j,i} = (4*h)^2/r := by simp [weight,he]

theorem weight_pos (hh : 0 ≤ h) (hr : 0 < r) (A : Finset I) : 0 ≤ weight h r A := by
  unfold weight
  split <;> positivity

theorem remove_one {i : I} {A : Finset I} (ha : 2 ≤ A.card) (hi : i ∈ A) :
    4*h * weight h r (toggle i A) = weight h r A := by
  have hc := Finset.card_erase_of_mem hi
  have h₀ : A ≠ ∅ := Finset.card_pos.mp (by omega) |>.ne_empty
  have h₁ : A.erase i ≠ ∅ := Finset.card_pos.mp (by omega) |>.ne_empty
  simp only [toggle, ite_eq_left hi, weight, ite_eq_right h₀, ite_eq_right h₁]
  rw [← mul_div_assoc, ← pow_succ', show (A.erase i).card + 1 = A.card by omega]

theorem add_one {i : I} {A : Finset I} (ha : A ≠ ∅) (hi : i ∉ A) :
    weight h r (toggle i A) = 4*h * weight h r A := by
  simp only [toggle, ite_eq_right hi, weight, ite_eq_right ha,
    ite_eq_right (insert_ne_empty _ _), card_insert_of_notMem hi]
  rw [pow_succ', mul_div_assoc]

variable [Fintype I]

/-- Effective jump rate out of an ordered configuration. -/
def rate (N : ℕ) (h r : ℝ) := 2 * N * h^2 / r

theorem rate_pos (N : ℕ) (h : ℝ) (hr : 0 < r) : 0 ≤ rate N h r := by
  unfold rate
  positivity

theorem all_flips (h r : ℝ) :
    (∑ i : I, 2*h * weight h r (toggle i ∅)) = 4 * rate (Fintype.card I) h r := by
  simp [rate]
  ring

omit [Fintype I] in
theorem flips_in (hh : 0 ≤ h) (hr : 0 < r) {A : Finset I} (ha : A ≠ ∅)
    {R : ℝ} (hR : (A.card:ℝ) ≤ R) (h₁ : A.card = 1 → r ≤ R) :
    (∑ i ∈ A, 2*h * weight h r (toggle i A)) ≤ R/2 * weight h r A := by
  by_cases hc : A.card = 1
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hc
    have he := h₁ hc
    simp only [sum_singleton, toggle_singleton_self, weight_empty, weight_singleton]
    calc
      _ = r/2 * (4*h/r) := by field_simp; ring
      _ ≤ _ := by gcongr
  have hs : 2 ≤ A.card := by have := card_pos.mpr (nonempty_iff_ne_empty.mpr ha); omega
  calc
    _ = ∑ _i ∈ A, weight h r A / 2 := by
      refine sum_congr rfl fun i hi => ?_
      linarith [remove_one (h := h) (r := r) hs hi]
    _ = A.card / 2 * weight h r A := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (weight_pos hh hr _)

theorem flips_out (hh : 0 ≤ h) (hr : 0 < r)
    (hs : 16 * (Fintype.card I : ℝ) * h^2 ≤ 1)
    {A : Finset I} (ha : A ≠ ∅) :
    (∑ i ∈ (univ \ A), 2*h * weight h r (toggle i A)) ≤ weight h r A / 2 := by
  calc
    _ = ∑ _i ∈ (univ \ A), 8*h^2 * weight h r A := by
      refine sum_congr rfl fun i hi => ?_
      rw [add_one ha (mem_sdiff.mp hi).2]
      ring
    _ ≤ ∑ _i : I, 8*h^2 * weight h r A :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
        mul_nonneg (by positivity) (weight_pos hh hr A)
    _ ≤ weight h r A / 2 := by
      rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (weight_pos hh hr A)

theorem flips_le (hh : 0 ≤ h) (hr : 0 < r)
    (hs : 16 * (Fintype.card I : ℝ) * h^2 ≤ 1) (A : Finset I)
    {R : ℝ} (hR : (A.card:ℝ) ≤ R) (h₁ : A.card = 1 → r ≤ R) :
    (∑ i : I, 2*h * weight h r (toggle i A)) ≤
      (R + 4 * rate (Fintype.card I) h r) * weight h r A := by
  by_cases ha : A = ∅
  · subst A
    rw [all_flips, weight_empty, mul_one]
    simp only [card_empty, Nat.cast_zero] at hR
    linarith
  rw [← sum_sdiff (subset_univ A), add_comm]
  have hx : (1:ℝ) ≤ R := le_trans
    (by exact_mod_cast (show 1 ≤ A.card from card_pos.mpr (nonempty_iff_ne_empty.mpr ha))) hR
  have hp := rate_pos (Fintype.card I) h hr
  apply (add_le_add (flips_in hh hr ha hR h₁) (flips_out hh hr hs ha)).trans
  rw [div_eq_inv_mul (weight h r A), ← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (weight_pos hh hr A)

end Gacs.Readout
