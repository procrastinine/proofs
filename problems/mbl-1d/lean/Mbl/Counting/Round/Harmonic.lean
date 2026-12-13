module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Summing the rounding costs

At residual dimension j the mean error is bounded by twice the
smaller of one and the initial leakage divided by j. The sum is
bounded by a continuous antiderivative, including the first step
where the maximum switches between its two regimes.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.Round

open Real Finset

/-- The bound before normalization by the number of vectors. -/
def potential (a : ℝ) (m : ℕ) := ∑ j ∈ range m, 2 * min 1 (a/((j:ℝ)+1))

@[simp] theorem potential_zero (a : ℝ) : potential a 0 = 0 := by simp [potential]

theorem potential_succ (a : ℝ) (m : ℕ) :
    potential a (m+1) = 2 * min 1 (a/((m:ℝ)+1)) + potential a m := by
  rw [potential,potential,sum_range_succ,add_comm]

private def area (a t : ℝ) := if t ≤ a then t else a*(1-log (a/t))

private theorem area_step {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    min 1 (a/(t+1)) + area a t ≤ area a (t+1) := by
  have ht' : 0 < t+1 := by positivity
  by_cases h : t+1 ≤ a
  · unfold area
    rw [ite_eq_left h,ite_eq_left (by linarith : t ≤ a),min_eq_left ((one_le_div ht').mpr h),add_comm]
  have hl := lt_of_not_ge h
  rw [area,area,ite_eq_right h,min_eq_right ((div_le_one ht').mpr hl.le)]
  by_cases hx : t ≤ a
  · rw [ite_eq_left hx]
    have hh := log_le_sub_one_of_pos (div_pos ha ht')
    have hu : 0 ≤ (a-t)*(1-a/(t+1)) :=
      mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr ((div_le_one ht').mpr hl.le))
    have he : (t+1)*(a/(t+1)) = a := mul_div_cancel₀ a ht'.ne'
    linarith only [hu,he,mul_le_mul_of_nonneg_left hh ha.le]
  · rw [ite_eq_right hx]
    have hp := ha.trans (lt_of_not_ge hx)
    have hh := log_le_sub_one_of_pos (div_pos hp ht')
    rw [log_div hp.ne' ht'.ne'] at hh
    rw [log_div ha.ne' hp.ne',log_div ha.ne' ht'.ne']
    have he : a*(t/(t+1)) + a/(t+1) = a := by field_simp
    linarith only [he,mul_le_mul_of_nonneg_left hh ha.le]

private theorem area_bound {a : ℝ} (ha : 0 < a) (m : ℕ) :
    potential a m ≤ 2*area a m := by
  induction m with
  | zero => simp [area,ha.le]
  | succ m ih =>
    rw [potential_succ,Nat.cast_succ]
    linarith [area_step ha (Nat.cast_nonneg m)]

/-- This includes the exactly invariant case a=0, with zero error. -/
theorem harmonic {a : ℝ} {m : ℕ} (ha : 0 ≤ a) (hm : 0 < m) (hu : a ≤ m) :
    potential a m / m ≤ 2*(a/m)*(1-log (a/m)) := by
  have hp : 0 < (m:ℝ) := by positivity
  rcases ha.eq_or_lt with h|h
  · subst a
    simp [potential]
  have he : area a m = a*(1-log (a/m)) := by
    unfold area
    split
    next hh =>
      rw [le_antisymm hu hh,div_self hp.ne',log_one]
      ring
    next => rfl
  refine (div_le_div_of_nonneg_right (area_bound h m) hp.le).trans_eq ?_
  rw [he]
  ring

end Mbl.Counting.Round
