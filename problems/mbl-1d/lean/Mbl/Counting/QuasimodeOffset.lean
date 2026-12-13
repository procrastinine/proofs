module

public import Mbl.Counting.QuasimodeIntervals
public import Mathlib.MeasureTheory.Integral.Average

/-!
# Choosing a common offset of the bins

For a pair of real readings, the expected number of grid boundaries
between them is their distance divided by the bin width. The number
of boundaries bounds the indicator of separation. One offset therefore
works for the entire finite weighted list of pairs.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting

open Finset MeasureTheory

variable {r : ℝ}

private def step (r t : ℝ) : ℝ := ⌊t/r⌋

private lemma step_mono (hr : 0 < r) : Monotone (step r) := by
  intro x y hxy
  unfold step
  exact Int.cast_le.mpr (Int.floor_mono (div_le_div_of_nonneg_right hxy hr.le))

private lemma step_integral (hr : 0 < r) (x : ℝ) :
    (∫ t in (0:ℝ)..r, step r (x+t)) = (∫ t in (0:ℝ)..r, step r t) + x := by
  have hs (t : ℝ) : step r (r+t) = step r t + 1 := by
    rw [step, step, add_comm r, add_div, div_self hr.ne', Int.floor_add_one]
    push_cast
    rfl
  have hi (a b : ℝ) : IntervalIntegrable (step r) volume a b := (step_mono hr).intervalIntegrable
  have hp : (∫ t in (0:ℝ)..x, step r (r+t)) = (∫ t in (0:ℝ)..x, step r t) + x := by
    simp_rw [hs]
    rw [intervalIntegral.integral_add (hi _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  rw [intervalIntegral.integral_comp_add_left, add_zero] at hp ⊢
  have h₁ := intervalIntegral.integral_add_adjacent_intervals (hi 0 r) (hi r (r+x))
  have h₂ := intervalIntegral.integral_add_adjacent_intervals (hi 0 x) (hi x (x+r))
  rw [hp, add_comm r x] at h₁
  linarith

private def boundaries (r x y t : ℝ) : ℝ :=
  step r (max x y+t) - step r (min x y+t)

private lemma boundary_stats (hr : 0 < r) (x y : ℝ) :
    IntervalIntegrable (boundaries r x y) volume 0 r ∧
      (∫ t in (0:ℝ)..r, boundaries r x y t) = |x-y| := by
  have hi (a : ℝ) : IntervalIntegrable (fun t => step r (a+t)) volume 0 r :=
    ((step_mono hr).comp (monotone_const.add monotone_id)).intervalIntegrable
  refine ⟨(hi _).sub (hi _), ?_⟩
  unfold boundaries
  rw [intervalIntegral.integral_sub (hi _) (hi _), step_integral hr, step_integral hr,
    add_sub_add_left_eq_sub, max_sub_min_eq_abs, abs_sub_comm]

private lemma split_cost (hr : 0 < r) (x y t : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    w - w * boundaries r x y t ≤ if bin r (-t) x = bin r (-t) y then w else 0 := by
  have h₀ : 0 ≤ boundaries r x y t := sub_nonneg.mpr
    (step_mono hr (add_le_add (min_le_max : min x y ≤ max x y) (le_refl t)))
  split_ifs with h
  · exact sub_le_self _ (mul_nonneg hw h₀)
  · have h₁ : 1 ≤ boundaries r x y t := by
      unfold boundaries step
      unfold bin at h
      simp only [sub_neg_eq_add] at h
      have hn : ⌊(max x y+t)/r⌋ ≠ ⌊(min x y+t)/r⌋ := by
        rcases le_total x y with hxy | hyx
        · rw [max_eq_right hxy, min_eq_left hxy]
          exact Ne.symm h
        · rw [max_eq_left hyx, min_eq_right hyx]
          exact h
      have hl := Int.floor_mono (div_le_div_of_nonneg_right
        (add_le_add (min_le_max : min x y ≤ max x y) (le_refl t)) hr.le)
      norm_cast
      omega
    exact sub_nonpos.mpr (le_mul_of_one_le_right hw h₁)

/-- A single grid captures the total weight up to the first absolute
moment divided by the width. Repeated readings, weights of zero and
arbitrarily small spacings are allowed. -/
theorem weighted_offset {A : Type*} [Fintype A] (hr : 0 < r)
    (x y w : A → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ u : ℝ, (∑ i, w i) - (∑ i, w i * |x i - y i|) / r ≤
      ∑ i, if bin r u (x i) = bin r u (y i) then w i else 0 := by
  let F (i : A) (t : ℝ) := w i * boundaries r (x i) (y i) t
  have hi (i : A) : IntervalIntegrable (F i) volume 0 r :=
    (boundary_stats hr _ _).1.const_mul _
  have hu : IntegrableOn (fun t => ∑ i, F i t) (Set.Ioc 0 r) :=
    integrable_finsetSum _ fun i _ => (hi i).1
  obtain ⟨t,_,ht⟩ := exists_le_setAverage (by rw [Real.volume_Ioc, sub_zero]; positivity)
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) hu
  rw [setAverage_eq, Real.volume_real_Ioc_of_le hr.le, sub_zero, smul_eq_mul,
    ← intervalIntegral.integral_of_le hr.le,
    intervalIntegral.integral_finsetSum (fun i _ => hi i), ← div_eq_inv_mul] at ht
  have he (i : A) : (∫ t in (0:ℝ)..r, F i t) = w i * |x i-y i| := by
    rw [show F i = _ from rfl, intervalIntegral.integral_const_mul, (boundary_stats hr _ _).2]
  simp_rw [he] at ht
  refine ⟨-t, (sub_le_sub_left ht _).trans ?_⟩
  rw [← sum_sub_distrib]
  exact sum_le_sum fun i _ => split_cost hr _ _ t (hw i)

end Mbl.Counting
