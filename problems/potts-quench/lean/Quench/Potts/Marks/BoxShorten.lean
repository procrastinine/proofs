module

public import Quench.Potts.Marks.BoxLine
public import Quench.Potts.Torus.SpinContactAverage

/-!
# Shortening a time period down to the measured block

Overlapping pairs of measurements are charged to their single-site
second moment. They contribute in proportion to the ratio of the
support size to the averaging length.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.SpinTorus.BoxMark

open Matrix Heat
variable {C : Type*} {j n m t a b : ℕ} {r c d l : ℝ} {P : Bulk l}
variable [Fintype C] [DecidableEq C] {k h : ℕ} (Y : BoxMark C j)
local notation "w₀" => weight (scale P) (bond l)
local notation "Z" => unmarked C (scale P) (bond l)
variable [NeZero n] [NeZero m]

theorem thin_interval {j k : ℕ} (x : ℝ) (hx : 0 ≤ x) (a : Fin k) :
    intervalMean k (fun b => if distance a b ≤ j then x else 0) ≤
      (2*(j+1:ℕ) : ℝ)/k*x := by
  let g (t : ℕ) : ℝ := if t ≤ j then x else 0
  have hg (t : ℕ) : 0 ≤ g t := by unfold g;split <;> positivity
  have hu : (∑ t ∈ range k, g t) ≤ (j+1:ℕ)*x := by
    calc
      _ ≤ ∑ t ∈ range (j+1), (x:ℝ) := by
        simp only [g,← sum_filter]
        refine sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) (fun _ _ _ => hx)
        exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp ht).2)
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left ((distance_sum g hg a).trans
    (mul_le_mul_of_nonneg_left hu (by norm_num))) (show 0 ≤ (k:ℝ)⁻¹ by positivity)).trans ?_
  push_cast
  exact le_of_eq (by ring)

variable [Nonempty C] (D : Calibrated C P) [NeZero h]
include D

theorem block_compare [NeZero k] (hk : k+j ≤ h) (hm : h ≤ m)
    (hp : ∀ (i : Fin h) (p : Fin n), 0 ≤ Y.pair P i p)
    {v : ℝ} (hv : 0 ≤ v) {E : ℕ → ℝ} (he : ∀ i, 0 ≤ E i)
    (hb : ∀ i, j < i → i < k →
      Y.line P n k (Fin.ofNat m i) ≤ v * Y.line P n k (Fin.ofNat h i) + E i) :
    Y.block P n m k ≤ v * Y.block P n h k +
      (intervalMean k fun a => intervalMean k fun b => E (distance a b)) +
      ((2*(j+1:ℕ) : ℝ)/k)*Y.pair P (0:Fin m) (0:Fin n) := by
  let f (a b : Fin k) := if distance a b ≤ j then Y.pair P (0:Fin m) (0:Fin n) else 0
  have he' : (intervalMean k fun a => intervalMean k (f a)) ≤
      ((2*(j+1:ℕ) : ℝ)/k)*Y.pair P (0:Fin m) (0:Fin n) := by
    refine le_trans ?_ (intervalMean_const (j := k) _).le
    exact intervalMean_mono fun a => thin_interval _ (Y.contact_nonneg D) a
  refine le_trans ?_ (add_le_add_right he' _)
  rw [block_distance _ _ (by omega),block_distance _ _ (by omega),
    ← mul_intervalMean,← intervalMean_add,← intervalMean_add]
  refine intervalMean_mono fun a => ?_
  rw [← mul_intervalMean,← intervalMean_add,← intervalMean_add]
  refine intervalMean_mono fun b => ?_
  by_cases hi : distance a b ≤ j
  · rw [show f a b = _ from ite_eq_left hi]
    exact (Y.line_bound D _).trans (le_add_of_nonneg_left
      (add_nonneg (mul_nonneg hv (Y.line_nonneg _ hp _)) (he _)))
  rw [show f a b = _ from ite_eq_right hi,add_zero]
  exact hb _ (lt_of_not_ge hi) (distance_lt a b)

theorem block_shorten [NeZero k] (hk : k+j ≤ h) (hm : h ≤ m)
    (hp : ∀ (i : Fin h) (p : Fin n), 0 ≤ Y.pair P i p) :
    Y.block P n m k ≤ growth C P n ^ (m-h) * Y.block P n h k +
      ((2*(j+1:ℕ) : ℝ)/k)*Y.pair P (0:Fin m) (0:Fin n) := by
  obtain ⟨S,ho,_⟩ := RowSpectrum.exists_orthonormal C n (Equiv.refl C)
  have hh (i : ℕ) (hi : j < i) (hi' : i < k) :
      Y.line P n k (Fin.ofNat m i) ≤ growth C P n^(m-h) *
        Y.line P n k (Fin.ofNat h i) + 0 := by
    rw [add_zero]
    exact ho.line_shorten D Y k hi (by omega) hm
  simpa only [intervalMean_const,add_zero] using
    Y.block_compare D hk hm hp (pow_pos (growth_pos D n) (m-h)).le
      (E := fun _ => 0) (fun _ => le_rfl) hh

end Quench.Potts.SpinTorus.BoxMark
