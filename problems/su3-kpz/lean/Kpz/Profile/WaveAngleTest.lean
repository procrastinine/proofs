module

public import Kpz.Profile.WaveAngleGrowth

/-!
# Testing an analytic lift

A bounded test can depend on the entire sample. After multiplying the
lift by that test, the expectation remains analytic on the strip and
has a common growth bound on every smaller closed strip.
-/

@[expose] public section
noncomputable section

open Filter Metric Set MeasureTheory Real
open scoped Topology ComplexConjugate

namespace Kpz.Profile.Cut.Angle

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {f : Ω → ℂ → ℂ} {c : ℂ} {B n t : ℝ}

variable {P : Ω → ℝ}

attribute [local irreducible] stripPhase

theorem test_moment (hf : ∀ ω, PhasePath (f ω)) (hm : Measurable (Function.uncurry f))
    (he : EnergyBound μ f n B) (hn : 1 ≤ n) (hB : 0 ≤ B)
    (hP : Measurable P) (hP' : ∀ ω, |P ω| ≤ 1) (hc : |c.im| ≤ t/2) (ht : t < 1) :
    Integrable (fun ω => (P ω:ℂ) * stripPhase (f ω) c) μ ∧
    ∫ ω, ‖(P ω:ℂ) * stripPhase (f ω) c‖ ∂μ ≤ growthBound B n t * exp |c.re| := by
  obtain ⟨hi,h⟩ := exponential_moment hf hm he hn hB hc ht
  have h₀ (ω) : ‖(P ω:ℂ) * stripPhase (f ω) c‖ ≤ ‖stripPhase (f ω) c‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hP' ω)
  have h₁ := hi.norm.mono'
    (hP.complex_ofReal.aestronglyMeasurable.mul hi.aestronglyMeasurable) (.of_forall h₀)
  exact ⟨h₁,(integral_mono h₁.norm hi.norm h₀).trans h⟩

theorem test_derivative (hf : ∀ ω, PhasePath (f ω)) (hm : Measurable (Function.uncurry f))
    (he : EnergyBound μ f n B) (hn : 1 ≤ n) (hB : 0 ≤ B)
    (hP : Measurable P) (hP' : ∀ ω, |P ω| ≤ 1) (z : ℂ) (hz : z ∈ strip) :
    Integrable (fun ω => deriv (fun w => (P ω:ℂ) * stripPhase (f ω) w) z) μ ∧
    HasDerivAt (fun w => ∫ ω, (P ω:ℂ) * stripPhase (f ω) w ∂μ)
      (∫ ω, deriv (fun w => (P ω:ℂ) * stripPhase (f ω) w) z ∂μ) z := by
  let g : Ω → ℂ → ℂ := fun ω z => (P ω:ℂ) * stripPhase (f ω) z
  have ha (ω) : AnalyticOnNhd ℂ (g ω) strip :=
    analyticOnNhd_const.mul (hf ω).lift
  have hg : Measurable (Function.uncurry g) :=
    (hP.complex_ofReal.comp measurable_fst).mul (lift_measurable hm)
  have hz' : |z.im| < 1/2 := hz
  let s := 2*|z.im|
  let t := (1+s)/2
  have hs : s < 1 := by unfold s; linarith
  have ht : t < 1 := by unfold t; linarith
  have hz₀ : |z.im| ≤ s/2 := by unfold s; linarith
  have hr := radius_pos hs
  have hp := growthBound_pos (n := n) hB ht
  have hi : Integrable (fun ω => g ω z) μ :=
    (test_moment hf hm he hn hB hP hP' hz₀ hs).1
  have hb (w : ℂ) (hw : w ∈ sphere z (radius s)) :
      Integrable (fun ω => ‖g ω w‖) μ ∧
      ∫ ω, ‖g ω w‖ ∂μ ≤ growthBound B n t * exp (|z.re| + radius s) := by
    have he' : ‖w-z‖ = radius s := by simpa only [mem_sphere,dist_eq_norm] using hw
    have hw₀ : |w.im| ≤ t/2 := by
      have hi := (Complex.abs_im_le_norm (w-z)).trans_eq he'
      rw [Complex.sub_im,radius] at hi
      unfold t
      linarith [abs_sub_abs_le_abs_sub w.im z.im]
    have hw₁ : |w.re| ≤ |z.re| + radius s := by
      have hi := (Complex.abs_re_le_norm (w-z)).trans_eq he'
      rw [Complex.sub_re] at hi
      linarith [abs_sub_abs_le_abs_sub w.re z.re]
    obtain ⟨h₁,h₂⟩ := test_moment hf hm he hn hB hP hP' hw₀ ht
    exact ⟨h₁.norm,h₂.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hw₁) hp.le)⟩
  exact (mean_derivative (f := g) (fun ω => (ha ω).mono (disk_strip hz₀ hs)) hr hg
    (measurable_derivative hg ha hz) hi hb)

theorem test_analytic (hf : ∀ ω, PhasePath (f ω)) (hm : Measurable (Function.uncurry f))
    (he : EnergyBound μ f n B) (hn : 1 ≤ n) (hB : 0 ≤ B)
    (hP : Measurable P) (hP' : ∀ ω, |P ω| ≤ 1) :
    AnalyticOnNhd ℂ (fun z => ∫ ω, (P ω:ℂ) * stripPhase (f ω) z ∂μ) strip := by
  refine DifferentiableOn.analyticOnNhd ?_ strip_open
  intro z hz
  exact (test_derivative hf hm he hn hB hP hP' z hz).2.differentiableAt.differentiableWithinAt

end Kpz.Profile.Cut.Angle
