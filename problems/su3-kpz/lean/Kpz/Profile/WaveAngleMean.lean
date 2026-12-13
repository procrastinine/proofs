module

public import Kpz.Profile.WaveAngleGradient
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Averaging the gradient bound

A uniform bound on the expected absolute imaginary part on one
circle gives the corresponding first moment of the derivative. A
nonnegative random weight can remain inside both expectations.
-/

@[expose] public section
noncomputable section

open Filter Metric Set MeasureTheory Real
open scoped Topology ComplexConjugate

namespace Kpz.Profile.Cut.Angle

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
  {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]
  {c : ℂ} {R B : ℝ}


theorem integral_bound_prod {f : Ω → Y → ℝ} {b : Y → ℝ}
    (hm : Measurable (Function.uncurry f)) (hn : ∀ ω y, 0 ≤ f ω y)
    (hi : ∀ᵐ y ∂ν, Integrable (fun ω => f ω y) μ ∧ ∫ ω, f ω y ∂μ ≤ b y)
    (hb : Integrable b ν) :
    Integrable (Function.uncurry f) (μ.prod ν) ∧
      Integrable (fun ω => ∫ y, f ω y ∂ν) μ ∧
      ∫ ω, ∫ y, f ω y ∂ν ∂μ ≤ ∫ y, b y ∂ν := by
  have h : Integrable (Function.uncurry f) (μ.prod ν) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr
      ⟨hi.mono fun y hy => hy.1, hb.mono' ?_ ?_⟩
    · exact hm.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
    filter_upwards [hi] with y hy
    simp only [Function.uncurry_apply_pair,Real.norm_of_nonneg (hn _ _),
      Real.norm_of_nonneg (integral_nonneg (fun ω => hn ω y))]
    exact hy.2
  refine ⟨h,h.integral_prod_left,?_⟩
  rw [integral_integral_swap h]
  exact integral_mono_ae h.integral_prod_right hb (hi.mono fun y hy => hy.2)

theorem integral_bound_circle {f : Ω → ℂ → ℝ} (hR : 0 < R)
    (hm : Measurable (Function.uncurry f)) (hn : ∀ ω z, 0 ≤ f ω z)
    (hi : ∀ z ∈ sphere c R, Integrable (fun ω => f ω z) μ ∧ ∫ ω, f ω z ∂μ ≤ B) :
    Integrable (fun ω => circleAverage (f ω) c R) μ ∧
      ∫ ω, circleAverage (f ω) c R ∂μ ≤ B := by
  let ν := volume.restrict (Ioc 0 (2*π))
  have hπ : 0 < 2*π := by positivity
  let g := fun ω t => f ω (circleMap c R t)
  have hg : Measurable (Function.uncurry g) :=
    hm.comp (measurable_fst.prodMk ((continuous_circleMap c R).measurable.comp measurable_snd))
  have hb : Integrable (fun _ => B) ν := integrable_const _
  obtain ⟨_,ha,h⟩ := integral_bound_prod hg (fun ω t => hn ω _) (.of_forall fun t =>
    hi _ (circleMap_mem_sphere c hR.le t)) hb
  simp only [circleAverage,intervalIntegral.integral_of_le hπ.le,smul_eq_mul]
  refine ⟨ha.const_mul _,?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2*π)⁻¹)).trans_eq ?_
  unfold ν
  rw [← intervalIntegral.integral_of_le hπ.le,intervalIntegral.integral_const,sub_zero,
    smul_eq_mul,inv_mul_cancel_left₀ hπ.ne']

theorem weighted_gradient {f : Ω → ℂ → ℂ} {p : Ω → ℝ} (hR : 0 < R)
    (ha : ∀ ω, AnalyticOnNhd ℂ (f ω) (closedBall c R))
    (hm : Measurable (Function.uncurry f))
    (hd : Measurable (fun ω => deriv (f ω) c))
    (hp : Measurable p) (hn : ∀ ω, 0 ≤ p ω)
    (hi : ∀ z ∈ sphere c R, Integrable (fun ω => p ω * |(f ω z).im|) μ ∧
      ∫ ω, p ω * |(f ω z).im| ∂μ ≤ B) :
    Integrable (fun ω => p ω * ‖deriv (f ω) c‖) μ ∧
      ∫ ω, p ω * ‖deriv (f ω) c‖ ∂μ ≤ (2/R)*B := by
  let g := fun ω z => p ω * |(f ω z).im|
  have hg : Measurable (Function.uncurry g) :=
    (hp.comp measurable_fst).mul (continuous_abs.measurable.comp (Complex.continuous_im.measurable.comp hm))
  have hg' (ω z) : 0 ≤ g ω z := mul_nonneg (hn ω) (abs_nonneg _)
  obtain ⟨h₁,h₂⟩ := integral_bound_circle hR hg hg' hi
  have h₃ (ω) : p ω * ‖deriv (f ω) c‖ ≤ 2/R * circleAverage (g ω) c R := by
    refine (mul_le_mul_of_nonneg_left (gradient (ha ω) hR) (hn ω)).trans_eq ?_
    unfold g
    simp_rw [← smul_eq_mul (p ω),circleAverage_fun_smul,smul_eq_mul]
    ring
  have h₄ := h₁.const_mul (2/R)
  have h₅ : Integrable (fun ω => p ω * ‖deriv (f ω) c‖) μ := by
    refine h₄.mono' (hp.mul hd.norm).aestronglyMeasurable (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hn ω) (norm_nonneg _))]
    exact h₃ ω
  refine ⟨h₅,(integral_mono h₅ h₄ h₃).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h₂ (by positivity)

end Kpz.Profile.Cut.Angle
