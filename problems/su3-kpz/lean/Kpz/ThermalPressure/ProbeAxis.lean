import Kpz.ThermalPressure.ProbeSquare

/-!
# Derivative of the tested lift after subtracting the sine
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


open PhaseEnergy

attribute [local irreducible] stripPhase

def RegularRow (μ : Measure Ω) (F : Ω → ℂ → ℂ) : Prop :=
  ∀ T ∈ Ico (1/2:ℝ) 1, ∃ B, PhaseEnergy μ F T B

def axisSignal (μ : Measure Ω) (Z : Jet.Test Ω) (F : Ω → ℂ → ℂ) (x : ℝ) :=
  (averageLift μ Z F x).im

def axisError (μ : Measure Ω) (Z : Jet.Test Ω) (F : Ω → ℂ → ℂ) :=
  realLift μ Z F - axisSignal μ Z F

namespace RegularRow

omit [IsFiniteMeasure μ] in
lemma path (h : RegularRow μ F) (w : Ω) : PhasePath (F w) := by
  obtain ⟨_,hh⟩ := h (1/2) (by norm_num)
  exact hh.phase w

omit [IsFiniteMeasure μ] in
lemma measurable (h : RegularRow μ F) : Measurable (Function.uncurry F) := by
  obtain ⟨_,hh⟩ := h (1/2) (by norm_num)
  exact hh.measurable

lemma mean (h : RegularRow μ F) : StripMean μ F := by
  refine ⟨fun w => (h.path w).analytic,h.measurable,fun z hz => ?_⟩
  let t := 2 * |z.im|
  have hs : t < 1 := by change |z.im| < 1/2 at hz;unfold t;linarith
  have hp : |z.im| ≤ t/2 := by unfold t;linarith
  have ht : (1+t)/2 ∈ Ico (1/2:ℝ) 1 := by
    have h₀ : 0 ≤ t := by unfold t;positivity
    exact ⟨by linarith,by linarith⟩
  obtain ⟨B,hb⟩ := h _ ht
  refine ⟨radius t, μ.real univ*2+B,radius_pos hs,disk_strip hp hs,fun y hy => ?_⟩
  obtain ⟨hi,he⟩ := hb.energy y (by linarith [(disk_width (n:=1) le_rfl hp hy).2])
  have hv : Integrable (fun w => F w y) μ := ((integrable_const (2:ℝ)).add hi).mono'
    (h.measurable.comp measurable_prodMk_right).aestronglyMeasurable
      (.of_forall fun w => norm_energy (F w y) (F w (conj y)))
  refine ⟨hv,(integral_mono hv.norm ((integrable_const (2:ℝ)).add hi)
    (fun w => norm_energy (F w y) (F w (conj y)))).trans ?_⟩
  simp only [Pi.add_apply,integral_add (integrable_const _) hi,integral_const,smul_eq_mul]
  exact add_le_add le_rfl he

lemma lift (h : RegularRow μ F) : StripMean μ (fun w => stripPhase (F w)) :=
  PhaseEnergy.regular h

lemma real (h : RegularRow μ F) (Z : Jet.Test Ω) (x : ℝ) :
    axisSignal μ Z F x = ∫ w, Z.z w * (F w x).im ∂μ := by
  have he := (h.mean.tested Z).integrable (strip_real x)
  refine (integral_im he).symm.trans (integral_congr_ae (.of_forall fun w => ?_))
  exact Complex.im_ofReal_mul _ _

omit [IsFiniteMeasure μ] in
lemma differential (h : RegularRow μ F) (x : ℝ) (w : Ω) :
    deriv (F w) x = Complex.I * deriv (stripPhase (F w)) x * F w x := by
  have hf := h.path w
  have hx := strip_real x
  have he : (fun z => Complex.exp (Complex.I * stripPhase (F w) z)) =ᶠ[𝓝 (x:ℂ)] F w := by
    filter_upwards [strip_open.mem_nhds hx] with y hy using hf.exponential y hy
  have hd := ((hf.lift _ hx).differentiableAt.hasDerivAt.const_mul Complex.I).cexp
  rw [← he.deriv_eq,hd.deriv,hf.exponential x hx]
  ring

lemma differentiate (h : RegularRow μ F) (Z : Jet.Test Ω) (x : ℝ) :
    HasDerivAt (axisError μ Z F)
      (∫ w, (Z.z w:ℂ) * ((1-F w x)*deriv (stripPhase (F w)) x) ∂μ).re x := by
  let U := fun w z => (Z.z w:ℂ) * stripPhase (F w) z
  let V := fun w z => (Z.z w:ℂ) * F w z
  have hl : StripMean μ U := h.lift.tested Z
  have hr : StripMean μ V := h.mean.tested Z
  have hx := strip_real x
  have hd := (hl.derivative hx).add ((hr.derivative hx).const_mul Complex.I)
  have hi : Integrable (fun w => deriv (U w) x) μ := by
    simpa only [iteratedDeriv_one] using (hl.jet hx 1).1
  have hj : Integrable (fun w => deriv (V w) x) μ := by
    simpa only [iteratedDeriv_one] using (hr.jet hx 1).1
  have he : (∫ w, deriv (U w) x ∂μ) + Complex.I * ∫ w, deriv (V w) x ∂μ =
      ∫ w, (Z.z w:ℂ) * ((1-F w x)*deriv (stripPhase (F w)) x) ∂μ := by
    rw [←integral_const_mul,←integral_add hi (hj.const_mul _)]
    refine integral_congr_ae (.of_forall fun w => ?_)
    have hf := h.path w
    dsimp only [U,V]
    rw [deriv_const_mul _ (hf.lift _ hx).differentiableAt,
      deriv_const_mul _ (hf.analytic _ hx).differentiableAt,h.differential]
    linear_combination (Z.z w:ℂ) * deriv (stripPhase (F w)) x * F w x * Complex.I_mul_I
  have hh := hd.real_of_complex
  rw [he] at hh
  refine hh.congr_of_eventuallyEq (.of_forall fun y => ?_)
  simp [axisError,realLift,testedLift,axisSignal,averageLift,U,V,sub_eq_add_neg]

end RegularRow

end Kpz.ThermalPressure
