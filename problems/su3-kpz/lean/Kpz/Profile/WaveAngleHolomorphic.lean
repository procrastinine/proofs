module

public import Kpz.Profile.WaveAngleMean
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Integrating a random analytic function

A boundary estimate in first mean suffices for differentiating under
the expectation. Cauchy's formula first gives a single integrable
majorant on the smaller disk, then a derivative bound on a still
smaller disk.
-/

@[expose] public section
noncomputable section

open Filter Metric Set MeasureTheory Real
open scoped Topology ComplexConjugate

namespace Kpz.Profile.Cut.Angle

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
  {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]
  {c : ℂ} {R B : ℝ}


lemma interior_bound {f : ℂ → ℂ} {w : ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hR : 0 < R) (hw : w ∈ closedBall c (R/2)) :
    ‖f w‖ ≤ 2 * circleAverage (fun z => ‖f z‖) c R := by
  have hw' : w ∈ ball c |R| := by
    rw [abs_of_pos hR]
    exact mem_ball.mpr ((mem_closedBall.mp hw).trans_lt (by linarith))
  have ha : DiffContOnCl ℂ f (ball c |R|) := by
    rw [abs_of_pos hR]
    exact (hf.differentiableOn.mono closure_ball_subset_closedBall).diffContOnCl
  have hl (z : ℂ) (hz : z ∈ sphere c R) : R/2 ≤ ‖z-w‖ := by
    rw [← dist_eq_norm]
    linarith [mem_closedBall.mp hw,mem_sphere.mp hz,dist_triangle z w c]
  have hc := hf.continuousOn.mono sphere_subset_closedBall
  have hne (z : ℂ) (hz : z ∈ sphere c R) : z-w ≠ 0 :=
    norm_pos_iff.mp ((half_pos hR).trans_le (hl z hz))
  have hg : ContinuousOn (fun z => ((z-c)/(z-w)) • f z) (sphere c R) :=
    ((continuousOn_id.sub continuousOn_const).div
      (continuousOn_id.sub continuousOn_const) hne).smul hc
  rw [← ha.circleAverage_smul_div hw',← smul_eq_mul,← circleAverage_fun_smul]
  refine norm_circleAverage_le_circleAverage_norm.trans (circleAverage_mono
    (ContinuousOn.circleIntegrable hR.le hg.norm)
    (ContinuousOn.circleIntegrable hR.le ((continuousOn_const (c := (2:ℝ))).smul hc.norm)) ?_)
  intro z hz
  rw [abs_of_pos hR] at hz
  rw [norm_smul,norm_div,← dist_eq_norm z,mem_sphere.mp hz,smul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    ((div_le_iff₀ ((half_pos hR).trans_le (hl z hz))).mpr (by linarith [hl z hz]))
    (norm_nonneg _)

lemma interior_derivative {f : ℂ → ℂ} {w : ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hR : 0 < R) (hw : w ∈ ball c (R/4)) :
    ‖deriv f w‖ ≤ (2 * circleAverage (fun z => ‖f z‖) c R) / (R/4) := by
  have hs : closedBall w (R/4) ⊆ closedBall c (R/2) := by
    intro z hz
    exact mem_closedBall.mpr
      (by linarith [mem_closedBall.mp hz,mem_ball.mp hw,dist_triangle z w c])
  have hd := hf.differentiableOn.mono
    ((closure_ball_subset_closedBall.trans hs).trans (closedBall_subset_closedBall (by linarith)))
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity : 0 < R/4)
    hd.diffContOnCl (fun z hz => interior_bound hf hR (hs (sphere_subset_closedBall hz)))

theorem mean_derivative {f : Ω → ℂ → ℂ}
    (ha : ∀ ω, AnalyticOnNhd ℂ (f ω) (closedBall c R)) (hR : 0 < R)
    (hm : Measurable (Function.uncurry f))
    (hd : Measurable (fun ω => deriv (f ω) c))
    (hi : Integrable (fun ω => f ω c) μ)
    (hb : ∀ z ∈ sphere c R, Integrable (fun ω => ‖f ω z‖) μ ∧ ∫ ω, ‖f ω z‖ ∂μ ≤ B) :
    Integrable (fun ω => deriv (f ω) c) μ ∧
    HasDerivAt (fun z => ∫ ω, f ω z ∂μ) (∫ ω, deriv (f ω) c ∂μ) c := by
  have hc := (integral_bound_circle (f := fun ω z => ‖f ω z‖)
    hR hm.norm (fun _ _ => norm_nonneg _) hb).1
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun z ω => f ω z) (F' := fun z ω => deriv (f ω) z)
    (ball_mem_nhds c (by positivity : 0 < R/4))
    (.of_forall fun z => (hm.comp measurable_prodMk_right).aestronglyMeasurable) hi
    hd.aestronglyMeasurable (.of_forall fun ω z hz => interior_derivative (ha ω) hR hz)
    ((hc.const_mul 2).div_const (R/4)) (.of_forall fun ω z hz => ?_)
  exact ((ha ω z (mem_closedBall.mpr
    (by linarith [mem_ball.mp hz]))).differentiableAt.hasDerivAt)

end Kpz.Profile.Cut.Angle
