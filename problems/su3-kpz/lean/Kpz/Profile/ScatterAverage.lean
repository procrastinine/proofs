import Kpz.Profile.ScatterCone

/-!
# Averaging on a ball

Averaging is a contraction for the supremum norm and controls mean
absolute errors under unrelated probability measures. Its dependence
on a translated argument is bounded by the variation of the density.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

variable {d : Type} [Fintype d] [DecidableEq d] [Nonempty d] {h M : ℝ}
  {f g : unitaryGroup d ℂ → ℝ}

/-- Average with respect to the tent density. -/
def average (h : ℝ) (f : unitaryGroup d ℂ → ℝ) : ℝ :=
  ∫ u, density h u * f u ∂rotationMeasure d

lemma average_const (d : Type) [Fintype d] [DecidableEq d] [Nonempty d]
    (hh : 0 < h) (c : ℝ) : average (d := d) h (fun _ => c) = c := by
  rw [average, integral_mul_const, integral_density d hh, one_mul]

lemma average_sub (h : ℝ) (hf : Continuous f) (hg : Continuous g) :
    average h f - average h g = average h (fun u => f u - g u) := by
  simp only [average, mul_sub]
  exact (integral_sub (Coherent.integrable_cont ((continuous_density _).mul hf))
    (Coherent.integrable_cont ((continuous_density _).mul hg))).symm

lemma abs_average (hh : 0 < h) :
    |average h f| ≤ average h (fun u => |f u|) := by
  simpa only [average, Real.norm_eq_abs, abs_mul, abs_of_nonneg (density_nonneg hh _)] using
    norm_integral_le_integral_norm (μ := rotationMeasure d) (fun u => density h u * f u)

lemma average_le (hh : 0 < h) (hf : Continuous f)
    (hm : ∀ u, dist u 1 < h → f u ≤ M) : average h f ≤ M := by
  refine le_trans ?_ (average_const d hh M).le
  refine integral_mono (Coherent.integrable_cont ((continuous_density h).mul hf))
    (Coherent.integrable_cont ((continuous_density h).mul continuous_const)) ?_
  intro u
  by_cases hu : dist u 1 < h
  · exact mul_le_mul_of_nonneg_left (hm u hu) (density_nonneg hh _)
  simp only [density_zero (le_of_not_gt hu), zero_mul, le_refl]

lemma average_translate (hh : 0 < h) (hf : Continuous f) (hm : ∀ u, |f u| ≤ M)
    (w : unitaryGroup d ℂ) :
    |average h (fun u => f (w⁻¹ * u)) - average h f| ≤
      (4 * coneFactor d / h * dist w 1) * M := by
  let a (u : unitaryGroup d ℂ) := density h (w * u) - density h u
  have hc : Continuous a :=
    ((continuous_density h).comp (continuous_const.mul continuous_id)).sub (continuous_density _)
  have he : average h (fun u => f (w⁻¹ * u)) - average h f =
      ∫ u, a u * f u ∂rotationMeasure d := by
    have hi := integral_mul_left_eq_self (μ := rotationMeasure d)
      (fun u => density h u * f (w⁻¹ * u)) w
    simp only [inv_mul_cancel_left] at hi
    rw [average, average, ← hi]
    have h₁ : Integrable (fun u => density h (w * u) * f u) (rotationMeasure d) :=
      Coherent.integrable_cont (((continuous_density h).comp
        (continuous_const.mul continuous_id)).mul hf)
    have h₂ : Integrable (fun u => density h u * f u) (rotationMeasure d) :=
      Coherent.integrable_cont ((continuous_density h).mul hf)
    rw [← integral_sub h₁ h₂]
    simp only [a, sub_mul]
  rw [he, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ u, ‖a u * f u‖ ∂rotationMeasure d := norm_integral_le_integral_norm _
    _ ≤ ∫ u, |a u| * M ∂rotationMeasure d := by
      refine integral_mono (Coherent.integrable_cont (hc.mul hf).norm)
        (Coherent.integrable_cont (hc.abs.mul continuous_const)) ?_
      intro u
      simpa only [Real.norm_eq_abs, abs_mul] using
        mul_le_mul_of_nonneg_left (hm u) (abs_nonneg (a u))
    _ ≤ _ := by
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right (density_translation hh w)
        ((abs_nonneg _).trans (hm 1))

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [FirstCountableTopology X] [T2Space X]
  {F : X → unitaryGroup d ℂ → ℝ}

lemma average_continuous (h : ℝ) (hc : Continuous (Function.uncurry F)) :
    Continuous fun x => average h (F x) := by
  have ht : Continuous (Function.uncurry fun x u => density h u * F x u) :=
    ((continuous_density h).comp continuous_snd).mul hc
  simpa only [Measure.restrict_univ, average] using
    continuous_parametric_integral_of_continuous (μ := rotationMeasure d) ht isCompact_univ

variable [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
  {μ : Measure X} [IsFiniteMeasure μ]

theorem average_integrated (hh : 0 < h) (hc : Continuous (Function.uncurry F))
    (hm : ∀ u, dist u 1 < h → (∫ x, |F x u| ∂μ) ≤ M) :
    (∫ x, |average h (F x)| ∂μ) ≤ M := by
  have hi : Integrable (Function.uncurry fun x u => density h u * |F x u|)
      (μ.prod (rotationMeasure d)) :=
    Coherent.integrable_cont (((continuous_density h).comp continuous_snd).mul hc.abs)
  have ht : Continuous fun u => ∫ x, |F x u| ∂μ := by
    have hc' : Continuous (Function.uncurry fun u x => |F x u|) := hc.abs.comp continuous_swap
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := μ) hc' isCompact_univ
  calc
    _ ≤ ∫ x, ∫ u, density h u * |F x u| ∂rotationMeasure d ∂μ :=
      integral_mono (Coherent.integrable_cont (average_continuous h hc).abs)
        hi.integral_prod_left (fun _ => abs_average hh)
    _ = average h (fun u => ∫ x, |F x u| ∂μ) := by
      rw [integral_integral_swap hi, average]
      simp_rw [integral_const_mul]
    _ ≤ M := average_le hh ht hm

end Kpz.Profile.Scatter
