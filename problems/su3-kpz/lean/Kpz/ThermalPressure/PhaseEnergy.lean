import Kpz.Profile.WaveAngleEnergy
import Kpz.Profile.WaveAngleIntegral

/-!
# Angular gradients for a finite interval of thermal momentum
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


/-- Uniform estimate on the slightly larger strip needed to differentiate a
lift on a strip of full width T. The parameter B may grow polynomially in the
inverse distance to the boundary. No conditional normalization is imposed. -/
structure PhaseEnergy (μ : Measure Ω) (F : Ω → ℂ → ℂ) (T B : ℝ) : Prop where
  closed : T < 1
  large : 1 ≤ B
  phase : ∀ w, PhasePath (F w)
  measurable : Measurable (Function.uncurry F)
  energy : ∀ z : ℂ, |z.im| ≤ (1+T)/4 →
    Integrable (fun w => Angle.energy (F w z) (F w (conj z))) μ ∧
    ∫ w, Angle.energy (F w z) (F w (conj z)) ∂μ ≤ B

namespace PhaseEnergy

attribute [local irreducible] stripPhase

lemma weighted (h : PhaseEnergy μ F T B) (ht : t ≤ T) (hz : |z.im| ≤ t/2)
    {p : Ω → ℝ} (hL : 1 ≤ L) (hp : Measurable p) (hp₀ : ∀ w, 0 ≤ p w)
    (hp₂ : ∀ w, p w ≤ 2) (hk : ∫ w, p w ∂μ ≤ K) :
    Integrable (fun w => p w * ‖deriv (stripPhase (F w)) z‖) μ ∧
    ∫ w, p w * ‖deriv (stripPhase (F w)) z‖ ∂μ ≤
      8 * ((log L + 2)*K + (2/L)*B)/(1-t) := by
  have hm : Measurable (Function.uncurry fun w => stripPhase (F w)) := lift_measurable h.measurable
  have ha (w) := (h.phase w).lift
  have hu := ht.trans_lt h.closed
  have hd := disk_strip hz hu
  have hi : Integrable p μ := (integrable_const (2:ℝ)).mono' hp.aestronglyMeasurable
    (.of_forall fun w => (Real.norm_of_nonneg (hp₀ w)).trans_le (hp₂ w))
  rw [show 8 * ((log L+2)*K + (2/L)*B)/(1-t) =
    2/radius t * ((log L+2)*K + (2/L)*B) by
      unfold radius
      rw [div_div_eq_mul_div,div_mul_eq_mul_div];ring]
  refine weighted_gradient (f := fun w => stripPhase (F w)) (radius_pos hu)
    (fun w => (ha w).mono hd) hm (measurable_derivative hm ha
      (hd (mem_closedBall_self (radius_pos hu).le))) hp hp₀ ?_
  intro y hy
  have hd' := sphere_subset_closedBall hy
  have hw := (disk_width (n:=1) le_rfl hz hd').2
  have he := h.energy y (by linarith)
  exact weighted_im (z := fun w => stripPhase (F w) y) hL
    (hm.comp measurable_prodMk_right) hi hp₀ hp₂ hk
    (fun w => (h.phase w).exponential y (hd hd'))
    (fun w => (h.phase w).reflection y (hd hd')) he.1 he.2

def slope (μ : Measure Ω) (B : ℝ) :=
  8*((log B+2)*μ.real univ+2)

lemma derivative (h : PhaseEnergy μ F T B) (ht : t ≤ T) (hz : |z.im| ≤ t/2) :
    Integrable (fun w => ‖deriv (stripPhase (F w)) z‖) μ ∧
    ∫ w, ‖deriv (stripPhase (F w)) z‖ ∂μ ≤ slope μ B/(1-t) := by
  have he := h.weighted ht hz h.large (p:= fun _ => 1) measurable_const
    (fun _ => zero_le_one) (fun _ => by norm_num) le_rfl
  have hB := zero_lt_one.trans_le h.large
  simpa only [one_mul,integral_const,smul_eq_mul,mul_one,div_mul_cancel₀ _ hB.ne',slope] using he

end PhaseEnergy

end Kpz.ThermalPressure
