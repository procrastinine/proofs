module

public import Squeezing.GraphCostAngularWindow

@[expose] public section

/-!
# Relative squeezing away from the cube-root scale
-/

noncomputable section
namespace Squeezing.GraphCost
open ChainOperators Conjecture Mixed MixedNoise OAT CubicTime PairNoise
open Filter
open scoped Topology

variable {n : ℕ → ℕ} {ρ : ∀ k, Op (n k + 2)} {t s R : ℕ → ℝ} {a κ C : ℝ}

/-- In the early range the angular error is small if tE ≪ √N.
At later times spin curvature increases the ideal variance,
so the weaker condition √N E ≪ t² suffices. -/
def Outer (n : ℕ → ℕ) (t E : ℕ → ℝ) :=
  Tendsto (fun k => min (t k*E k/Real.sqrt (particles (n k)))
    (Real.sqrt (particles (n k))*E k/t k^2)) atTop (𝓝 0)

theorem outer_bound (m : ℕ) {t E : ℝ} (ha : a ≠ 0) (hc : 0 < C) (ht : 0 < t) (he : 0 ≤ E) :
    |a*t/2| * (4*(C*E)/|a|)/Real.sqrt (particles m)/Real.sqrt (prediction m (a*t/2) 0) ≤
      (2*C+48*C/|a|^3)*min (t*E/Real.sqrt (particles m)) (Real.sqrt (particles m)*E/t^2) := by
  have hs := Mixed.scale_positive m
  have hn := size_pos m
  have ha' := abs_pos.mpr ha
  rcases le_total (t*E/Real.sqrt (particles m)) (Real.sqrt (particles m)*E/t^2) with h|h
  · rw [min_eq_left h]
    have hh := Real.sqrt_le_sqrt (prediction_lower m (a*t/2) 0)
    rw [add_zero,Real.sqrt_one] at hh
    refine (div_le_self (by positivity) hh).trans ?_
    rw [rescale ha,abs_of_pos ht]
    exact le_trans (le_of_eq (by ring : 2*(t*(C*E))/Real.sqrt (particles m) =
      2*C*(t*E/Real.sqrt (particles m))))
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))
  rw [min_eq_right h]
  have hz : a*t/2 ≠ 0 := div_ne_zero (mul_ne_zero ha ht.ne') (by norm_num)
  refine (perturbation_late m hz _).trans (le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
      (by positivity : (0:ℝ) ≤ 2*C)) (by positivity)))
  rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ 4*(C*E)/|a|),root_scale,
    div_pow,div_pow,mul_pow,←sq_abs a]
  field_simp
  rw [Real.sq_sqrt hs.le]
  ring

theorem Outer.relative {E : ℕ → ℝ} (ho : Outer n t E) (ha : a ≠ 0) (hc : 0 < C)
    (ht : Tendsto t atTop atTop) (he : ∀ᶠ k in atTop, 0 ≤ E k) :
    Relative n (fun k => a*t k/2) (fun k => 4*(C*E k)/|a|) := by
  have hl := (show Tendsto _ _ _ from ho).const_mul (2*C+48*C/|a|^3)
  rw [mul_zero] at hl
  refine squeeze_zero' ?_ ?_ hl
  · filter_upwards [he] with k hk
    positivity
  filter_upwards [he,ht.eventually_gt_atTop 0] with k hk hu
  exact outer_bound _ ha hc hu hk

theorem Family.outer_law {σ : ∀ k, ℝ → Op (n k+2)} {E : ℕ → ℝ}
    (h : Family σ a (fun k => 4*(C*E k)/|a|) κ)
    (hc : 0 < C) (he : ∀ᶠ k in atTop, 0 ≤ E k)
    (ht : Tendsto t atTop atTop)
    (hu : Tendsto (fun k => t k/Real.sqrt (particles (n k))) atTop (𝓝 0))
    (ho : Outer n t E) :
    Tendsto (fun k => cost (σ k (t k))/target (n k) (a*t k/2) 0) atTop (𝓝 1) :=
  ((h.sequence (ht.eventually (eventually_ge_atTop 0))).relative_law (shear_early a hu)
    (ho.relative h.coupling hc ht he) (shear_top h.coupling ht)).2

end Squeezing.GraphCost
