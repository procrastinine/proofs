import Kpz.ThermalPressure.RowMoment

/-!
# Second moments from the imaginary part of an analytic phase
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

lemma norm_exp_thick {x : ℝ} {a : ℂ} (h : 0 ≤ x) (ha : Real.exp x = ‖a‖) :
    x^2 ≤ ‖a-1‖^2 := by
  apply pow_le_pow_left₀ h
  refine le_trans ?_ (norm_sub_norm_le a 1)
  rw [norm_one,← ha]
  linarith [Real.add_one_le_exp x]

lemma imaginary (h : PhasePath f) (hz : z ∈ strip) :
    |(stripPhase f z).im|^2 ≤ Angle.energy (f z) (f (conj z)) := by
  have hh := congrArg norm (h.exponential z hz)
  rw [Complex.norm_exp,Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub] at hh
  unfold Angle.energy
  rcases le_total (stripPhase f z).im 0 with hl | hl
  · rw [abs_of_nonpos hl]
    exact le_add_of_le_of_nonneg (norm_exp_thick (neg_nonneg.mpr hl) hh) (sq_nonneg _)
  have hf := congrArg norm (h.reflection z hz)
  rw [norm_one,norm_mul,Complex.norm_conj,←hh,Real.exp_neg] at hf
  have ha : Real.exp (stripPhase f z).im = ‖f (conj z)‖ := by
    rw [←one_mul (Real.exp _),← hf]
    field_simp
  rw [abs_of_nonneg hl]
  exact le_add_of_nonneg_of_le (sq_nonneg _) (norm_exp_thick hl ha)

lemma jensen {c : ℂ} {g : ℂ → ℝ} (hr : 0 < C)
    (hc : ContinuousOn g (sphere c C)) :
    (circleAverage g c C)^2 ≤ circleAverage (fun z => g z ^ 2) c C := by
  let m := circleAverage g c C
  have h₁ : ContinuousOn (fun z => (2*m) • g z) (sphere c C) :=
    (continuousOn_const (c:=2*m)).smul hc
  have h₂ : ContinuousOn (fun z => g z ^ 2 + m^2) (sphere c C) :=
    (hc.pow 2).add (continuousOn_const (c:=m^2))
  have hh := circleAverage_mono (h₁.circleIntegrable hr.le) (h₂.circleIntegrable hr.le)
    (fun y _ => by rw [smul_eq_mul];linear_combination sq_nonneg (g y-m))
  rw [circleAverage_fun_smul,circleAverage_fun_add (f₁:=fun z => g z^2)
    ((hc.pow 2).circleIntegrable hr.le)
    (continuousOn_const.circleIntegrable hr.le),circleAverage_const,smul_eq_mul] at hh
  dsimp [m] at hh
  linear_combination hh

lemma gradient_square {c : ℂ} (ha : AnalyticOnNhd ℂ f (closedBall c C)) (hr : 0 < C) :
    ‖deriv f c‖^2 ≤ (2/C)^2*circleAverage (fun z => |(f z).im|^2) c C := by
  have hi : ContinuousOn (fun z => |(f z).im|) (sphere c C) :=
    (Complex.continuous_im.comp_continuousOn
      (ha.continuousOn.mono sphere_subset_closedBall)).abs
  refine (pow_le_pow_left₀ (norm_nonneg _) (Angle.gradient ha hr) 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (jensen hr hi) (sq_nonneg _)

lemma derivative_square (h : StripMean μ F) (hr : 0 < C) (hz : closedBall z C ⊆ strip)
    (he : ∀ u ∈ sphere z C, Integrable (fun w => |(F w u).im|^2) μ ∧
      (∫ w, |(F w u).im|^2 ∂μ) ≤ B) :
    Integrable (fun w => ‖pathDerivative (F w) z‖^2) μ ∧
      (∫ w, ‖pathDerivative (F w) z‖^2 ∂μ) ≤ (2/C)^2*B := by
  have hm : Measurable (Function.uncurry (fun w u => |(F w u).im|^2)) :=
    (h.measurable.im.abs).pow_const _
  obtain ⟨ha,hb⟩ := integral_bound_circle hr hm (fun _ _ => sq_nonneg _) he
  have hk (w) : ‖pathDerivative (F w) z‖^2 ≤
      (2/C)^2*circleAverage (fun u => |(F w u).im|^2) z C := by
    rw [←(h.eqOn w (hz (mem_closedBall_self hr.le))).eq_of_nhds]
    exact gradient_square ((h.analytic w).mono hz) hr
  have hd := ha.const_mul ((2/C)^2)
  have hi : Integrable (fun w => ‖pathDerivative (F w) z‖^2) μ :=
    hd.mono' (((h.step.measurable.comp measurable_prodMk_right).norm.pow_const _).aestronglyMeasurable)
      (.of_forall fun w => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hk w))
  refine ⟨hi,(integral_mono hi hd hk).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)

end PhaseEnergy

end Kpz.ThermalPressure
