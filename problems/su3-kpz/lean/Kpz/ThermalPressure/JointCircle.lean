import Kpz.ThermalPressure.JointSecant

/-!
# A Cauchy bound uniform in the finite difference step
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut
open scoped Topology BigOperators

open Metric Set
open scoped ComplexConjugate

namespace Kpz.ThermalPressure

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {F : Ω → ℂ → ℂ} {t T B K L : ℝ} {z : ℂ}

open Angle


namespace PhaseEnergy

variable {f : ℂ → ℂ} {C : ℝ}
attribute [local irreducible] stripPhase pathDerivative
variable {x h : ℝ}

def secant (f : ℂ → ℂ) (x h : ℝ) := dslope f (x:ℂ) ((x+h:ℝ):ℂ)

lemma secant_value (f : ℂ → ℂ) (x : ℝ) (hp : 0 < h) :
    secant f x h = (f (x+h:ℝ) - f x) / (h:ℂ) := by
  have he := sub_smul_dslope f (x:ℂ) ((x+h:ℝ):ℂ)
  rw [smul_eq_mul,show ((x+h:ℝ):ℂ) - x = h by push_cast;ring] at he
  rw [secant, eq_div_iff (by exact_mod_cast hp.ne'), mul_comm]
  exact he

lemma secant_measurable (hf : Measurable (Function.uncurry F)) (x : ℝ) (hp : 0 < h) :
    Measurable (fun w => secant (F w) x h) := by
  simp_rw [secant_value _ _ hp]
  exact ((hf.comp (measurable_id.prodMk measurable_const)).sub
    (hf.comp (measurable_id.prodMk measurable_const))).div measurable_const

def secantCost (f : ℂ → ℂ) (x h : ℝ) (z : ℂ) :=
  8 * ‖secant f x h‖^2 + 4096*h^2 * (‖f z-1‖^2 + 4)

lemma secant_circle (hf : PhasePath f) (hp : 0 < h) (hs : h ≤ 1/8) (x : ℝ) :
    ‖deriv f x‖^2 ≤ circleAverage (secantCost f x h) (x:ℂ) (1/4) := by
  have hd : closedBall (x:ℂ) (1/4) ⊆ strip :=
    fun _ hz => lt_of_le_of_lt (strip_disk hz) (show (1/4:ℝ) < 1/2 by norm_num)
  have hu : AnalyticOnNhd ℂ (extrapolate f x h) (closedBall (x:ℂ) (1/4)) :=
    analyticOnNhd_const.sub (analyticOnNhd_const.mul
      (((hf.analytic.mono hd).dslope _).dslope _))
  have hr : 0 < (1/4:ℝ) := by norm_num
  have hc := hu.continuousOn.mono sphere_subset_closedBall
  have hm : circleAverage (extrapolate f x h) (x:ℂ) (1/4) = deriv f x := by
    rw [← extrapolate_at (h := h)]
    apply DiffContOnCl.circleAverage
    rw [abs_of_pos hr]
    exact (hu.differentiableOn.mono closure_ball_subset_closedBall).diffContOnCl
  have ht : ContinuousOn (secantCost f x h) (sphere (x:ℂ) (1/4)) := by
    have hz := (hf.analytic.mono hd).continuousOn.mono sphere_subset_closedBall
    exact continuousOn_const.add (continuousOn_const.mul
      (((hz.sub continuousOn_const).norm.pow 2).add continuousOn_const))
  rw [← hm]
  refine (pow_le_pow_left₀ (norm_nonneg _) norm_circleAverage_le_circleAverage_norm 2).trans
    ((jensen hr hc.norm).trans ?_)
  exact circleAverage_mono ((hc.norm.pow 2).circleIntegrable hr.le)
    (ht.circleIntegrable hr.le) (fun z hz => extrapolate_bound hf hp hs (by rwa [abs_of_pos hr] at hz))

end PhaseEnergy

end Kpz.ThermalPressure
