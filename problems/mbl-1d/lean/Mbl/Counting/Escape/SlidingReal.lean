module

public import Mbl.Counting.Escape.MovingIntegral
public import Mbl.Counting.Escape.Detection

/-!
# Escape of real charge transfer from every bounded interval

The square of the probability averaged over a translated time window,
times exp(−R²), is bounded by the Gaussian test averaged with a single
triangular window. This removes the starting time before taking a
limit or integrating over disorder.
-/

@[expose] public section

noncomputable section

namespace Mbl.Counting.Escape

open MeasureTheory Filter Mbl.Limits
open scoped Topology InnerProductSpace

open ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : ℝ → Dynamics E} {x : E} {ν : ℝ → Measure ℝ} [∀ t, IsProbabilityMeasure (ν t)]
    {T : ℝ}

/-- Bounded transfer seen in an arbitrary late observation window. -/
def sliding (ν : ℝ → Measure ℝ) (R u T : ℝ) :=
  moving (fun t => (ν t).real {x | |x| ≤ R}) u T

/-- Escape uniformly over the starting time for every fixed range. -/
def SlidesOut (ν : ℝ → Measure ℝ) : Prop :=
  ∀ R : ℝ, Tendsto (fun T => ⨆ u : ℝ, sliding ν R u T) atTop (𝓝 0)

omit [∀ t, IsProbabilityMeasure (ν t)] in
theorem sliding_nonneg (hT : 0 < T) (R u : ℝ) : 0 ≤ sliding ν R u T :=
  mul_nonneg (inv_nonneg.mpr hT.le)
    (intervalIntegral.integral_nonneg (by linarith) (fun _ _ => measureReal_nonneg))

variable (hx : ‖x‖ = 1)
    (hc : ∀ t a, (charFun (ν t) a).re = (⟪x,(U a).U t x⟫_ℂ).re)
include hx hc

/-- A bound valid simultaneously for every translate of the time
interval. No measurability of the supremum is required. -/
theorem sliding_sq (hT : 0 < T) (R u : ℝ) :
    (Real.exp (-(R^2)/2) * sliding ν R u T)^2 ≤
      triangular (fun t => gaussianTest (ν t)) T := by
  have h : Real.exp (-(R^2)/2) * sliding ν R u T ≤
      moving (fun t => gaussianTest (ν t)) u T := by
    have hi : IntegrableOn (fun t => gaussianTest (ν t)) (Set.Ioc u (u+T)) := by
      simp only [gaussian_auto hc]
      exact moving_integrable hx (measurable_auto hc) u T
    simp only [sliding,moving,intervalIntegral.integral_of_le (show u ≤ u+T by linarith)]
    rw [mul_left_comm,← integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (integral_mono_of_nonneg (ae_of_all _ fun _ =>
        mul_nonneg (Real.exp_pos _).le measureReal_nonneg) hi
        (ae_of_all _ fun t => range_le_gaussian (ν t) R)) (inv_nonneg.mpr hT.le)
  refine le_trans (pow_le_pow_left₀
    (mul_nonneg (Real.exp_pos _).le (sliding_nonneg hT R u)) h 2) ?_
  simp only [gaussian_auto hc]
  exact moving_sq hx (measurable_auto hc) u hT

/-- This form needs only the vanishing integrated projection. -/
theorem slides_of_integral (hz : (∫ a, (U a).memory x ∂gaussianReal 0 1) = 0) :
    SlidesOut ν := by
  intro R
  have hl := gaussian_limit hx hc
  rw [hz] at hl
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let b := Real.exp (-(R^2)/2)
  have hb : 0 < b := Real.exp_pos _
  filter_upwards [eventually_gt_atTop (0:ℝ),
    hl.eventually_lt_const (show 0 < (b*(ε/2))^2 by positivity)] with T hT ht
  have h (u : ℝ) : sliding ν R u T ≤ ε/2 := by
    by_contra! hg
    exact (lt_of_le_of_lt (sliding_sq hx hc hT R u) ht).not_ge
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hg.le hb.le) 2)
  have hu : BddAbove (Set.range (fun u => sliding ν R u T)) :=
    ⟨_,by rintro _ ⟨u,rfl⟩; exact h u⟩
  rw [Real.dist_eq,sub_zero,abs_of_nonneg
    ((sliding_nonneg hT R 0).trans (le_ciSup hu 0))]
  exact (ciSup_le h).trans_lt (half_lt_self hε)

/-- Either some positive angle set has a fixed component, or the
charge escapes uniformly in every sliding window. -/
theorem slides_of_no_angles (hz : volume {a | 0 < (U a).memory x} = 0) :
    SlidesOut ν := by
  refine slides_of_integral hx hc (le_antisymm (le_of_not_gt ?_)
    (integral_nonneg fun _ => sq_nonneg _))
  exact fun hp => (angles_of_integral hp).ne' hz

end Mbl.Counting.Escape
