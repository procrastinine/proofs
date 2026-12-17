import Kpz.ThermalPressure.JointCircle

/-!
# Derivative control by a single real secant on the strip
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

lemma secant_mean (ha : PhaseEnergy μ F T B) (ht : 1/2 ≤ T)
    (hi : Integrable (fun w => ‖secant (F w) x h‖^2) μ)
    (hb : (∫ w, ‖secant (F w) x h‖^2 ∂μ) ≤ K) (hz : z ∈ sphere (x:ℂ) (1/4)) :
    Integrable (fun w => secantCost (F w) x h z) μ ∧
      ∫ w, secantCost (F w) x h z ∂μ ≤ 8*K + 4096*h^2*(B+4*μ.real univ) := by
  have zh := strip_disk (sphere_subset_closedBall hz)
  obtain ⟨hf,he⟩ := ha.energy z (by linarith)
  have hm : Measurable fun w => F w z := ha.measurable.comp (measurable_id.prodMk measurable_const)
  have hn : Integrable (fun w => ‖F w z-1‖^2) μ :=
    hf.mono' (((hm.sub measurable_const).norm.pow_const 2).aestronglyMeasurable)
      (ae_of_all _ fun w => (Real.norm_of_nonneg (sq_nonneg _)).trans_le
        (le_add_of_nonneg_right (sq_nonneg _)))
  have hh := (integral_mono hn hf (fun _ => le_add_of_nonneg_right (sq_nonneg _))).trans he
  have hp : Integrable (fun w => ‖F w z-1‖^2+4) μ := hn.add (integrable_const _)
  refine ⟨(hi.const_mul 8).add (hp.const_mul (4096*h^2)),?_⟩
  simp only [secantCost]
  rw [integral_add (hi.const_mul _) (hp.const_mul _),integral_const_mul,integral_const_mul,
    integral_add hn (integrable_const _),integral_const,smul_eq_mul,mul_comm (μ.real _)]
  exact add_le_add (mul_le_mul_of_nonneg_left hb (by norm_num))
    (mul_le_mul_of_nonneg_left (add_le_add hh le_rfl) (by positivity))

theorem secant_derivative (ha : PhaseEnergy μ F T B) (hr : RegularRow μ F)
    (ht : 1/2 ≤ T) (hp : 0 < h) (hs : h ≤ 1/8)
    (hi : Integrable (fun w => ‖secant (F w) x h‖^2) μ)
    (hb : (∫ w, ‖secant (F w) x h‖^2 ∂μ) ≤ K) :
    ∫ w, ‖deriv (stripPhase (F w)) x‖^2 ∂μ ≤ 8*K + 4096*h^2*(B+4*μ.real univ) := by
  have hm : Measurable (Function.uncurry (fun w z => secantCost (F w) x h z)) := by
    have ha₀ : Measurable (fun p : Ω × ℂ => F p.1 p.2) := ha.measurable
    have ha₁ : Measurable (fun p : Ω × ℂ => secant (F p.1) x h) :=
      (secant_measurable ha.measurable x hp).comp measurable_fst
    simp only [secantCost]
    fun_prop
  obtain ⟨hu,hv⟩ := integral_bound_circle (c := (x:ℂ)) (μ := μ) (by norm_num : (0:ℝ)<1/4) hm
    (fun w z => by unfold secantCost; positivity) (fun _ hz => ha.secant_mean ht hi hb hz)
  have hd := (ha.short_slope hr ht (le_refl 1) x).1
  refine (integral_mono hd hu (fun w => ?_)).trans hv
  have he := secant_circle (ha.phase w) hp hs x
  rw [hr.differential,norm_mul,norm_mul,Complex.norm_I,real_unit (ha.phase w),
    one_mul,mul_one] at he
  exact he

end PhaseEnergy

end Kpz.ThermalPressure
