import Kpz.ThermalState.FusionSlots

/-!
# Cancellation of scalar phases and the exact physical pole
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


lemma segment_base (F : ℝ → ℂ) (s m : ℕ) (x : ℝ) (he : x = (1-(s:ℝ)-m)/2) :
    let g (k : ℕ) := F (k + x)
    segment F s m = (∑ j ∈ Finset.range (s+m), g j) - (∑ j ∈ Finset.range s, g j)
      - ∑ j ∈ Finset.range m, g j := by
  dsimp
  rw [Finset.sum_range_add,add_sub_cancel_left,segment,Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [he,Nat.cast_add]; congr 1; ring
  · rw [he]

lemma segment_comm (F : ℝ → ℂ) (s m : ℕ) : segment F s m = segment F m s := by
  rw [segment_base F s m _ rfl,segment_base F m s ((1-(s:ℝ)-m)/2) (by ring),Nat.add_comm m s]
  ring

lemma segment_reverse (F : ℝ → ℂ) (s m : ℕ) :
    segment F s m = ∑ j ∈ Finset.range m, (F ((j:ℝ) + ((s:ℝ)-m+1)/2) -
      F (-((j:ℝ) + ((s:ℝ)-m+1)/2))) := by
  rw [segment,Finset.sum_sub_distrib,Finset.sum_sub_distrib]
  congr 1
  rw [← Finset.sum_range_reflect (fun j : ℕ => F ((j:ℝ)+(1-(s:ℝ)-m)/2)) m]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h := Finset.mem_range.mp hj
  rw [Nat.cast_sub (by omega : j ≤ m-1),Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one]
  congr 1
  ring

def distance (s m k : ℕ) : ℝ := (k:ℝ) + (|(s:ℝ)-m|+1)/2

lemma distance_pos (s m k : ℕ) : 0 < distance s m k := by
  unfold distance; positivity

lemma segment_distance (F : ℝ → ℂ) (s m : ℕ) :
    segment F s m =
      ∑ k ∈ Finset.range (min s m), (F (distance s m k) - F (-distance s m k)) := by
  unfold distance
  rcases le_total m s with h|h
  · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
    exact segment_reverse _ _ _
  · rw [min_eq_left h,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h)),
      segment_comm]
    exact segment_reverse _ _ _

/-- Apply an arbitrary function to each shifted content. Even the
logarithmic contribution of a common normalization cancels, since it
only depends on the sum of height and width. -/
theorem slot_source (F : ℝ → ℂ) (N : ℕ → ℂ) (a s b m : ℕ) :
    boundaryDifference (fun x y => slots F x y b m + N (x+y)) a s =
      if b = a+1 then ∑ k ∈ Finset.range (min (s+1) m),
        (F (distance (s+1) m k) - F (-distance (s+1) m k)) else 0 := by
  rw [← segment_distance,← slot_difference,boundaryDifference,boundaryDifference,
    show a+1+s = a+(s+1) by omega,show a+1+(s+2) = a+2+(s+1) by omega]
  ring

def phaseDerivative (u : ℂ) (h : ℝ) : ℂ := Complex.I / (u + Complex.I*h)

lemma phase_difference {u h : ℝ} (hh : 0 < h) :
    phaseDerivative u h - phaseDerivative u (-h) =
      (2*h / (u^2+h^2) : ℝ) := by
  have hn (a : ℝ) (ha : a ≠ 0) : (u:ℂ) + Complex.I*a ≠ 0 := by
    intro he
    have hm := congrArg Complex.im he
    simp at hm
    exact ha hm
  have h₁ := hn h hh.ne'
  have h₂ := hn (-h) (neg_ne_zero.mpr hh.ne')
  have he : (u:ℂ)^2+(h:ℂ)^2 = ((u:ℂ)+Complex.I*h)*((u:ℂ)+Complex.I*(-h:ℝ)) := by
    push_cast
    linear_combination (h:ℂ)^2 * Complex.I_sq
  unfold phaseDerivative
  rw [Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_pow,he,
    Complex.ofReal_mul,Complex.ofReal_ofNat]
  field_simp
  push_cast
  linear_combination -2*(h:ℂ) * Complex.I_sq

end Kpz.ThermalState.Fusion
