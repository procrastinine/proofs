module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Differentiating a mean of analytic functions

One integrable bound for the samples on a disk also bounds their
derivatives on a smaller disk. Applying the same estimate twice gives
the curvature of the mean.
-/

@[expose] public section

noncomputable section

open Filter Metric MeasureTheory Set
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate.Square

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : ℂ → Ω → E}
  {c z : ℂ} {R : ℝ}

structure AnalyticSample (μ : Measure Ω) (F : ℂ → Ω → E) (c : ℂ) (R : ℝ) : Prop where
  measurable : ∀ z ∈ ball c R, AEStronglyMeasurable (F z) μ
  differentiable : ∀ᵐ ω ∂μ, DifferentiableOn ℂ (fun z => F z ω) (ball c R)
  bound : ∃ M : Ω → ℝ, Integrable M μ ∧ ∀ᵐ ω ∂μ, ∀ z ∈ ball c R, ‖F z ω‖ ≤ M ω

namespace AnalyticSample

def slopeAt (F : ℂ → Ω → E) (z : ℂ) (ω : Ω) := deriv (fun t => F t ω) z

lemma integrable (h : AnalyticSample μ F c R) (hz : z ∈ ball c R) :
    Integrable (F z) μ := by
  obtain ⟨M,hM,hb⟩ := h.bound
  exact hM.mono' (h.measurable z hz) (hb.mono fun _ hω => hω z hz)

lemma slope_measurable (h : AnalyticSample μ F c R) (hz : z ∈ ball c R) :
    AEStronglyMeasurable (slopeAt F z) μ := by
  classical
  let f : ℂ → Ω → E := fun w ω =>
    if w ∈ ball c R then slope (fun t => F t ω) z w else 0
  refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] z) (f := f) ?_ ?_
  · intro w
    by_cases hw : w ∈ ball c R
    · simp only [f, hw, ↓reduceIte, slope_def_module]
      exact aestronglyMeasurable_const.smul ((h.measurable w hw).sub (h.measurable z hz))
    · simp only [f, hw, ↓reduceIte]
      exact aestronglyMeasurable_const
  filter_upwards [h.differentiable] with ω hω
  refine (hω.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.tendsto_slope.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz)] with w hw
  simp only [f, hw, ↓reduceIte]

variable [CompleteSpace E]

lemma slope_sample (h : AnalyticSample μ F c R) {r : ℝ} (hr : r < R) :
    AnalyticSample μ (slopeAt F) c r := by
  have hs := ball_subset_ball (x := c) hr.le
  refine ⟨fun _ hz => h.slope_measurable (hs hz),?_,?_⟩
  · filter_upwards [h.differentiable] with ω hω
    exact ((hω.analyticOnNhd isOpen_ball).deriv.differentiableOn).mono hs
  let a := (R-r)/2
  have ha : 0 < a := half_pos (sub_pos.mpr hr)
  obtain ⟨M,hM,hb⟩ := h.bound
  refine ⟨fun ω => M ω / a,hM.div_const a,?_⟩
  filter_upwards [h.differentiable,hb] with ω hω hm
  intro w hw
  have hi : closedBall w a ⊆ ball c R := by
    intro t ht
    rw [mem_ball]
    have h₁ := mem_ball.mp hw
    have h₂ := mem_closedBall.mp ht
    unfold a at h₂
    linarith only [hr,h₁,h₂,dist_triangle t w c]
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le ha
    ((hω.mono (closure_ball_subset_closedBall.trans hi)).diffContOnCl)
    fun t ht => hm t (hi (sphere_subset_closedBall ht))

lemma first (h : AnalyticSample μ F c R) (hz : z ∈ ball c R) :
    HasDerivAt (fun t => ∫ ω, F t ω ∂μ) (∫ ω, slopeAt F z ω ∂μ) z := by
  obtain ⟨r,hr,hr'⟩ := exists_between (mem_ball.mp hz)
  obtain ⟨M,hM,hb⟩ := (h.slope_sample hr').bound
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := slopeAt F)
    (isOpen_ball.mem_nhds (mem_ball.mpr hr)) ?_ (h.integrable hz)
    (h.slope_measurable hz) hb hM ?_).2
  · filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact h.measurable w hw
  filter_upwards [h.differentiable] with ω hω
  exact fun w hw => (hω.differentiableAt
    (isOpen_ball.mem_nhds (ball_subset_ball hr'.le hw))).hasDerivAt

lemma analytic (h : AnalyticSample μ F c R) :
    AnalyticOnNhd ℂ (fun t => ∫ ω, F t ω ∂μ) (ball c R) := by
  exact DifferentiableOn.analyticOnNhd
    (fun _ hz => (h.first hz).differentiableAt.differentiableWithinAt) isOpen_ball

lemma second (h : AnalyticSample μ F c R) (hz : z ∈ ball c R) :
    iteratedDeriv 2 (fun t => ∫ ω, F t ω ∂μ) z =
      ∫ ω, iteratedDeriv 2 (fun t => F t ω) z ∂μ := by
  obtain ⟨r,hr,hr'⟩ := exists_between (mem_ball.mp hz)
  have he : deriv (fun t => ∫ ω, F t ω ∂μ) =ᶠ[𝓝 z]
      (fun t => ∫ ω, slopeAt F t ω ∂μ) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact (h.first hw).deriv
  simp only [show (2:ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_zero]
  exact he.deriv_eq.trans (((h.slope_sample hr').first (mem_ball.mpr hr)).deriv)

lemma second_integrable (h : AnalyticSample μ F c R) (hz : z ∈ ball c R) :
    Integrable (fun ω => iteratedDeriv 2 (fun t => F t ω) z) μ := by
  obtain ⟨r,hr,hr'⟩ := exists_between (mem_ball.mp hz)
  obtain ⟨r',hr₂,hr₂'⟩ := exists_between hr
  simp only [show (2:ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_zero]
  exact ((h.slope_sample hr').slope_sample hr₂').integrable (mem_ball.mpr hr₂)

end AnalyticSample

end Kpz.Profile.UniformColour.Certificate.Square
