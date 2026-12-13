module

public import Quench.Response.Reflection
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Tactic.Measurability
public import Mathlib.Tactic.Positivity

public section

/-!
# Analyticity under a spectral integral

Cauchy's estimate lets us use just the original integrable bound when differentiating
an integral depending on a complex parameter. In particular the spectral measure itself
need not be finite.
-/

open Filter Set Topology MeasureTheory Metric

namespace Quench

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

noncomputable section


/-- The derivative of a locally dominated holomorphic integral equals the integral
of the derivative. The same majorant works throughout a neighbourhood of the point. -/
theorem dominated_deriv {F : ℂ → Ω → ℂ} {z : ℂ} {g : Ω → ℝ}
    (hm : ∀ x, AEStronglyMeasurable (F x) μ) (hg : Integrable g μ)
    (h : ∀ᶠ x in 𝓝 z, ∀ a, DifferentiableAt ℂ (fun w => F w a) x ∧ ‖F x a‖ ≤ g a) :
    Integrable (fun a => deriv (fun w => F w a) z) μ ∧
    HasDerivAt (fun w => ∫ a, F w a ∂μ) (∫ a, deriv (fun w => F w a) z ∂μ) z := by
  obtain ⟨ε, hp, hh⟩ := Metric.eventually_nhds_iff.mp h
  have hb : 0 < ε / 2 := by linarith
  let D (x : ℂ) (a : Ω) := deriv (fun w => F w a) x
  have hi : Integrable (F z) μ := hg.mono' (hm z) (ae_of_all μ (fun a => (h.self_of_nhds a).2))
  have hd : AEStronglyMeasurable (D z) μ := by
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] z)
      (f := fun x a => slope (fun w => F w a) z x) (fun x => ?_) ?_
    · simp only [slope_def_field, div_eq_mul_inv]
      exact ((hm x).sub (hm z)).mul_const _
    · exact ae_of_all μ fun a => hasDerivAt_iff_tendsto_slope.mp
        (h.self_of_nhds a).1.hasDerivAt
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := D)
    (ball_mem_nhds z hb) (Eventually.of_forall hm) hi hd ?_ (hg.div_const (ε / 2)) ?_
  · refine ae_of_all μ fun a x hx => ?_
    have hsub : closedBall x (ε / 2) ⊆ ball z ε := by
      intro w hw
      have hw' := mem_closedBall.mp hw
      have hx' := mem_ball.mp hx
      exact mem_ball.mpr (by linarith [dist_triangle w x z])
    have hdiff : DifferentiableOn ℂ (fun w => F w a) (ball z ε) :=
      fun _ hw => (hh (mem_ball.mp hw) a).1.differentiableWithinAt
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hb
      (hdiff.diffContOnCl_ball hsub)
    exact fun w hw => (hh (mem_ball.mp (hsub (sphere_subset_closedBall hw))) a).2
  · refine ae_of_all μ fun a x hx => ?_
    exact (hh (lt_trans (mem_ball.mp hx) (by linarith : ε / 2 < ε)) a).1.hasDerivAt

/-- Almost sure domination can be checked here at every spectral point. -/
theorem analytic_integral {F : ℂ → Ω → ℂ} {z : ℂ} {g : Ω → ℝ}
    (hm : ∀ x, AEStronglyMeasurable (F x) μ) (hg : Integrable g μ)
    (h : ∀ᶠ x in 𝓝 z, ∀ a, DifferentiableAt ℂ (fun w => F w a) x ∧ ‖F x a‖ ≤ g a) :
    AnalyticAt ℂ (fun w => ∫ a, F w a ∂μ) z := by
  exact DifferentiableOn.analyticAt
    (fun _ hw => (dominated_deriv hm hg hw).2.differentiableAt.differentiableWithinAt)
    (eventually_eventually_nhds.mpr h)

end
end Quench
