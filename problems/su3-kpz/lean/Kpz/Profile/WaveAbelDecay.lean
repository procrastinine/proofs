module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Absorbing a polynomial prefactor into the correlation length

A uniform moment bound and exponential decay with a larger prefactor
imply a geometric bound with only a logarithmic loss in the rate.
-/

@[expose] public section
noncomputable section
open Real

namespace Kpz.Profile.Cut.Abel

lemma geometric_bound {a B ρ C L : ℝ} {l : ℕ} (hρ : 0 < ρ) (hL : 1 ≤ L)
    (hB : 0 ≤ B) (ha : a ≤ B) (hb : a ≤ B * exp ((C - l*ρ)*L)) :
    a ≤ B * exp C / (1 + ρ)^l := by
  rw [le_div_iff₀ (by positivity)]
  have he : (1+ρ)^l ≤ exp (l*ρ) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ρ]) _
  rcases le_total (l*ρ) C with h | h
  · exact (mul_le_mul_of_nonneg_right ha (by positivity)).trans
      (mul_le_mul_of_nonneg_left (he.trans (Real.exp_le_exp.mpr h)) hB)
  calc
    _ ≤ B * exp ((C - l*ρ)*L) * exp (l*ρ) :=
      mul_le_mul hb he (by positivity) (by positivity)
    _ ≤ _ := by
      rw [mul_assoc,← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB
      nlinarith

lemma geometric_of_two_bounds {a B c n U : ℝ} {l m : ℕ} (hc : 0 < c) (hn : 1 ≤ n)
    (hU : 0 < U) (hB : 0 ≤ B) (ha : a ≤ B)
    (hb : a ≤ B * n ^ m * exp (-(l:ℝ)*c/U^2)) :
    a ≤ B * exp m / (1 + c / (U^2 * (1 + log n)))^l := by
  have hl := Real.log_nonneg hn
  have hl' : 0 < 1 + log n := by positivity
  have hn' : 0 < n := by linarith
  refine geometric_bound (L := 1 + log n) (by positivity) (by linarith) hB ha (hb.trans ?_)
  rw [mul_assoc,← Real.exp_log hn',← Real.exp_nat_mul,← Real.exp_add,Real.log_exp]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB
  have he : (m - l * (c/(U^2 * (1 + log n)))) * (1 + log n) =
      m * (1 + log n) - l*c/U^2 := by
    field_simp
  rw [he,neg_mul,neg_div,← sub_eq_add_neg]
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) _

end Kpz.Profile.Cut.Abel
