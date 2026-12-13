module

public import Squeezing.WaveQuantumDifference

@[expose] public section

/-!
# A discrete cutoff with controlled differences
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset


/-- The width of the next averaging box is chosen so the displacements
of any number of steps add up to at most a quarter of the radius. -/
def width (R : ℝ) (m : ℕ) := ⌊R / (4*(m+1:ℝ)*(m+2))⌋₊ + 1

def cutoff (R : ℝ) : ℕ → Weight
  | 0 => fun x => if (x:ℝ) ≤ R+R/4 then 1 else 0
  | k+1 => average (width R k) (cutoff R k)

variable {R : ℝ} {x : ℤ} {k m : ℕ}

theorem width_pos (R : ℝ) (m : ℕ) : 0 < width R m := Nat.succ_pos _

theorem width_loss (hR : 0 < R) (m i : ℕ) (hi : i < width R m) :
    (i:ℝ) ≤ R/(4*(m+1:ℝ))-R/(4*(m+2:ℝ)) := by
  have hh : (i:ℝ) ≤ (⌊R / (4*(m+1:ℝ)*(m+2))⌋₊:ℝ) := by
    exact_mod_cast Nat.lt_succ_iff.mp hi
  apply (hh.trans (Nat.floor_le (by positivity))).trans
  exact le_of_eq (by field_simp; ring)

theorem width_ratio (hR : 0 < R) (m : ℕ) :
    2 / (width R m:ℝ) ≤ 8*(m+2:ℝ)^2/R := by
  have hh : R / (4*(m+1:ℝ)*(m+2)) ≤ (width R m:ℝ) := by
    simpa only [width,Nat.cast_add,Nat.cast_one] using
      (Nat.lt_floor_add_one (R / (4*(m+1:ℝ)*(m+2)))).le
  have hp : 0 < (width R m:ℝ) := by exact_mod_cast width_pos R m
  rw [div_le_div_iff₀ hp hR]
  have he := (div_le_iff₀ (by positivity)).mp hh
  nlinarith only [he,mul_nonneg hp.le (show (0:ℝ) ≤ m+2 by positivity)]

theorem cutoff_nonneg (R : ℝ) (k : ℕ) (x : ℤ) : 0 ≤ cutoff R k x := by
  induction k generalizing x with
  | zero => simp only [cutoff]; split <;> norm_num
  | succ k ih => exact average_nonneg ih _ _

theorem cutoff_inner (hR : 0 < R) (k : ℕ)
    (hx : (x:ℝ) ≤ R+R/(4*(k+1:ℝ))) : cutoff R k x = 1 := by
  induction k generalizing x with
  | zero =>
    simp only [Nat.cast_zero,zero_add,mul_one] at hx
    exact ite_eq_left hx
  | succ k ih =>
    apply average_const (width_pos R k)
    intro i hi
    apply ih
    push_cast at hx ⊢
    rw [add_assoc,one_add_one_eq_two] at hx
    linarith only [width_loss hR k i hi,hx]

theorem cutoff_one (hR : 0 < R) (k : ℕ) (hx : (x:ℝ) ≤ R) :
    cutoff R k x = 1 := cutoff_inner hR _ (hx.trans (le_add_of_nonneg_right (by positivity)))

theorem cutoff_zero (k : ℕ) (hx : R+R/4 < (x:ℝ)) :
    cutoff R k x = 0 := by
  induction k generalizing x with
  | zero => exact ite_eq_right hx.not_ge
  | succ k ih =>
    apply average_const (width_pos R k)
    intro i _
    apply ih
    push_cast
    exact hx.trans_le (le_add_of_nonneg_right (Nat.cast_nonneg _))

/-- This estimate is uniform in the chosen maximum order, including
for the first differences that control the collective noise. -/
theorem cutoff_diff (hR : 0 < R) (hm : m ≤ k) (x : ℤ) :
    |diff m (cutoff R k) x| ≤ (8*(m+1:ℝ)^2/R)^m := by
  induction k generalizing m x with
  | zero =>
    obtain rfl := Nat.le_zero.mp hm
    rw [diff_zero,pow_zero]
    simp only [cutoff]
    split <;> norm_num
  | succ k ih =>
    rw [cutoff]
    rcases Nat.eq_or_lt_of_le hm with rfl|h
    · apply (next_difference (ih (le_refl k)) _ _).trans
      rw [pow_succ' _ k,Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two]
      refine mul_le_mul (width_ratio hR k) ?_ (by positivity) (by positivity)
      exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (by norm_num))
        hR.le) _
    rw [diff_average]
    exact average_bound (width_pos R k) (ih (Nat.le_of_lt_succ h)) x

theorem cutoff_le (hR : 0 < R) (k : ℕ) (x : ℤ) : cutoff R k x ≤ 1 := by
  simpa only [diff_zero,pow_zero,abs_of_nonneg (cutoff_nonneg R k x)] using
    cutoff_diff hR (Nat.zero_le k) x

end Squeezing.WaveQuantum
