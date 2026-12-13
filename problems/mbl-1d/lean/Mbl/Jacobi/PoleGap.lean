module

public import Mbl.Jacobi.PartialFractions
public import Mbl.Jacobi.PoleBounds
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Bounds on individual pole separations and principal parts
-/

@[expose] public section
noncomputable section

open Finset

namespace Mbl.Jacobi

/-- Distinct real nodes with inverse distances at most H. -/
structure PoleGap {I : Type*} (e : I → ℝ) (H : ℝ) : Prop where
  nonneg : 0 ≤ H
  simple : Function.Injective e
  bound : ∀ i j, |(e i - e j)⁻¹| ≤ H

variable {I : Type*} {e f d u : I → ℝ} {H M L R : ℝ}

lemma PoleGap.remove (h : PoleGap e H) {i j : I} (hij : i ≠ j) {x b : ℝ}
    (hx : |(e i - e j) * x| ≤ b) : |x| ≤ H * b := by
  have hz := sub_ne_zero.mpr (h.simple.ne hij)
  simpa only [← abs_mul, inv_mul_cancel_left₀ hz] using
    (mul_le_mul (h.bound i j) hx (abs_nonneg _) h.nonneg)

variable [Fintype I]

def gapCost (n : ℕ) (M L : ℝ) := L * (1 + 2*M) ^ n

lemma Hermite.Separated.gap [DecidableEq I] (h : Hermite.Separated e M L) :
    PoleGap e (gapCost (Fintype.card I) M L) := by
  have hM := h.radius
  have hL := h.scale
  have h0 : 0 ≤ gapCost (Fintype.card I) M L := by unfold gapCost; positivity
  refine ⟨h0, h.injective, fun i j => ?_⟩
  by_cases hij : i = j
  · simpa only [hij, sub_self, inv_zero, abs_zero] using h0
  rw [abs_inv, inv_le_iff_one_le_mul₀ (abs_pos.mpr (sub_ne_zero.mpr (h.injective.ne hij)))]
  refine (h.mass i).trans ?_
  rw [← prod_erase_mul _ _ (mem_erase.mpr ⟨Ne.symm hij, mem_univ _⟩), abs_mul, abs_prod,
    gapCost, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) hL
  refine (prod_le_prod₀ (g := fun _ => 1 + 2*M) (fun _ _ => abs_nonneg _) ?_).trans ?_
  · intro j _
    exact (abs_sub ..).trans ((add_le_add (h.inside i) (h.inside j)).trans (by linarith))
  · rw [prod_const]
    exact pow_le_pow_right₀ (by linarith) (card_le_univ _)

lemma PoleGap.slope_bound (h : PoleGap e H) (hf : ∀ i, |f i| ≤ |u i|)
    (hu : ∀ i, |u i| ≤ 1) (i : I) :
    |Poles.slopes e f i| ≤ (2 * Fintype.card I * H) * |u i| := by
  have h0 := h.nonneg
  rw [Poles.slopes, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  calc
    _ ≤ 2 * ∑ _j : I, |u i| * H := by
      refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs ..).trans
        (sum_le_sum fun j _ => ?_)) (by norm_num)
      rw [div_eq_mul_inv, abs_mul, abs_mul]
      exact mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) ((hf j).trans (hu j))).trans
        (hf i)) (h.bound i j) (abs_nonneg _) (abs_nonneg _)
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

lemma PoleGap.controlled (h : PoleGap e H) {s : Finset ℝ}
    (hf : ∀ i, |f i| ≤ |u i|) (hu : ∀ i, |u i| ≤ 1)
    (hd : ∀ i, d i ∈ s) (hr : 1 ≤ R) (hh : 2 * Fintype.card I * H ≤ R)
    (hspan : ∀ i, ∀ a ∈ s, |d i - a| ≤ R) :
    Hermite.Controlled d (fun i => f i ^ 2) (Poles.slopes e f) u s R := by
  refine ⟨zero_le_one.trans hr, hu, fun i => ?_, fun i => ?_, hd, hspan⟩
  · rw [abs_pow, sq]
    exact mul_le_mul (((hf i).trans (hu i)).trans hr) (hf i) (abs_nonneg _) (zero_le_one.trans hr)
  · exact (h.slope_bound hf hu i).trans (mul_le_mul_of_nonneg_right hh (abs_nonneg _))

end Mbl.Jacobi
