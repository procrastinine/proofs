import Kpz.Profile.WaveAngleEnergy

/-!
# Commuting every hierarchy derivative with a finite tested spectral average
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut
open scoped Topology BigOperators

open Metric Set
open scoped ComplexConjugate

namespace Kpz.ThermalPressure

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
  {F : Ω → ℂ → ℂ} {t T B K L : ℝ} {z : ℂ}

open Angle


/-- Holomorphic sample paths with a locally uniform first moment. -/
structure StripMean (μ : Measure Ω) (F : Ω → ℂ → ℂ) : Prop where
  analytic : ∀ w, AnalyticOnNhd ℂ (F w) strip
  measurable : Measurable (Function.uncurry F)
  moment : ∀ z ∈ strip, ∃ R C : ℝ, 0 < R ∧ closedBall z R ⊆ strip ∧
    ∀ y ∈ closedBall z R, Integrable (fun w => F w y) μ ∧ ∫ w, ‖F w y‖ ∂μ ≤ C

namespace StripMean

attribute [local irreducible] pathDerivative

omit [SFinite μ] in
lemma integrable (h : StripMean μ F) (hz : z ∈ strip) :
    Integrable (fun w => F w z) μ := by
  obtain ⟨_,_,hr,_,hi⟩ := h.moment z hz
  exact (hi z (mem_closedBall_self hr.le)).1

lemma derivative (h : StripMean μ F) (hz : z ∈ strip) :
    HasDerivAt (fun y => ∫ w, F w y ∂μ) (∫ w, deriv (F w) z ∂μ) z := by
  obtain ⟨R,C,hr,hs,hi⟩ := h.moment z hz
  refine (mean_derivative (B:=C) (fun w => (h.analytic w).mono hs) hr h.measurable
    (measurable_derivative h.measurable h.analytic hz) (h.integrable hz) ?_).2
  intro y hy
  have hx := hi y (sphere_subset_closedBall hy)
  exact ⟨hx.1.norm,hx.2⟩

theorem mean (h : StripMean μ F) :
    AnalyticOnNhd ℂ (fun y => ∫ w, F w y ∂μ) strip := by
  refine DifferentiableOn.analyticOnNhd ?_ strip_open
  exact fun _ hz => (h.derivative hz).differentiableAt.differentiableWithinAt

omit [SFinite μ] in
lemma eqOn (h : StripMean μ F) (w : Ω) (hz : z ∈ strip) :
    deriv (F w) =ᶠ[𝓝 z] pathDerivative (F w) := by
  filter_upwards [strip_open.mem_nhds hz] with y hy
  exact (pathDerivative_eq (h.analytic w y hy).differentiableAt).symm

lemma step (h : StripMean μ F) : StripMean μ (fun w => pathDerivative (F w)) := by
  refine ⟨fun w z hz => (h.analytic w z hz).deriv.congr (h.eqOn w hz),
    measurable_path h.measurable,fun z hz => ?_⟩
  obtain ⟨R,C,hr,hs,hi⟩ := h.moment z hz
  have hc (y : ℂ) (hy : y ∈ sphere z R) :
      Integrable (fun w => ‖F w y‖) μ ∧ ∫ w, ‖F w y‖ ∂μ ≤ C := by
    have hh := hi y (sphere_subset_closedBall hy)
    exact ⟨hh.1.norm,hh.2⟩
  obtain ⟨ha,hb⟩ := integral_bound_circle hr h.measurable.norm (fun _ _ => norm_nonneg _) hc
  have hs' := (closedBall_subset_closedBall (show R/8 ≤ R by linarith)).trans hs
  refine ⟨R/8,2*C/(R/4),by positivity,hs',fun y hy => ?_⟩
  let W := fun w => 2 * circleAverage (fun x => ‖F w x‖) z R / (R/4)
  have hw : Integrable W μ := (ha.const_mul 2).div_const _
  have hd (w) : ‖pathDerivative (F w) y‖ ≤ W w := by
    rw [pathDerivative_eq (h.analytic w y (hs' hy)).differentiableAt]
    exact interior_derivative ((h.analytic w).mono hs) hr
      (mem_ball.mpr ((mem_closedBall.mp hy).trans_lt (by linarith)))
  have hf : Integrable (fun w => pathDerivative (F w) y) μ :=
    hw.mono' ((measurable_path h.measurable).comp measurable_prodMk_right).aestronglyMeasurable
      (.of_forall hd)
  refine ⟨hf,(integral_mono hf.norm hw hd).trans ?_⟩
  unfold W
  rw [integral_div,integral_const_mul]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num)) (by positivity)

theorem jet (h : StripMean μ F) (hz : z ∈ strip) (j : ℕ) :
    Integrable (fun w => iteratedDeriv j (F w) z) μ ∧
    iteratedDeriv j (fun y => ∫ w, F w y ∂μ) z = ∫ w, iteratedDeriv j (F w) z ∂μ := by
  induction j generalizing F with
  | zero => simp only [iteratedDeriv_zero]; exact ⟨h.integrable hz,True.intro⟩
  | succ j ih =>
    have he (w) := (h.eqOn w hz).iteratedDeriv_eq j
    have hd : deriv (fun y => ∫ w, F w y ∂μ) =ᶠ[𝓝 z]
        fun y => ∫ w, pathDerivative (F w) y ∂μ := by
      filter_upwards [strip_open.mem_nhds hz] with y hy
      rw [(h.derivative hy).deriv]
      exact integral_congr_ae (.of_forall fun w => (h.eqOn w hy).eq_of_nhds)
    simp only [iteratedDeriv_succ',he,hd.iteratedDeriv_eq j]
    exact ih h.step

lemma realJet {f : ℂ → ℂ} (h : AnalyticOnNhd ℂ f strip) (j : ℕ) (x : ℝ) :
    iteratedDeriv j (fun y : ℝ => (f y).re) x = (iteratedDeriv j f x).re := by
  induction j generalizing f with
  | zero => simp
  | succ j ih =>
    have he : deriv (fun y : ℝ => (f y).re) = fun y : ℝ => (deriv f y).re := by
      funext y
      have hz : (y:ℂ) ∈ strip := by change |(y:ℂ).im| < 1/2; simp
      exact (h (y:ℂ) hz).differentiableAt.hasDerivAt.real_of_complex.deriv
    rw [iteratedDeriv_succ',iteratedDeriv_succ',he]
    exact ih h.deriv

theorem real_average (h : StripMean μ F) (x : ℝ) (j : ℕ) :
    Integrable (fun w => iteratedDeriv j (fun y : ℝ => (F w y).re) x) μ ∧
    iteratedDeriv j (fun y : ℝ => (∫ w, F w y ∂μ).re) x =
      ∫ w, iteratedDeriv j (fun y : ℝ => (F w y).re) x ∂μ := by
  have hz : (x:ℂ) ∈ strip := by change |(x:ℂ).im| < 1/2; simp
  obtain ⟨hi,he⟩ := h.jet hz j
  simp_rw [show ∀ w, iteratedDeriv j (fun y : ℝ => (F w y).re) x =
    (iteratedDeriv j (F w) x).re from fun w => realJet (h.analytic w) j x]
  rw [realJet h.mean j x,he]
  exact ⟨hi.re,(integral_re hi).symm⟩

end StripMean

end Kpz.ThermalPressure
