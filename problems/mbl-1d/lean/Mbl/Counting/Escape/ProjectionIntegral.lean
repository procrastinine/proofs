module

public import Mbl.Counting.BlockWindow
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Averages of projections for a family of unitary groups

An arbitrary parameter indexes the unitary groups. Only their real
autocorrelations need to be measurable in that parameter. Integrating
the triangular observation window then gives the integrated squared
norm of the time averages, which tends to the integrated memory.
-/

@[expose] public section

noncomputable section

namespace Mbl.Counting.Escape

open MeasureTheory Filter Mbl.Limits
open scoped Topology InnerProductSpace

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {D : Ω → Dynamics E} {x : E} {T : ℝ}

variable (hx : ‖x‖ = 1) (hm : ∀ t, Measurable (fun a => (D a).autocorrelation x t))

include hx hm

omit [CompleteSpace E] in
private theorem weighted_product (hT : 0 < T) :
    Integrable (Function.uncurry (fun t a => 2*(T-t)/T^2 * (D a).autocorrelation x t))
      ((volume.restrict (Set.Ioc 0 T)).prod μ) := by
  have hw : Continuous (fun t : ℝ => 2*(T-t)/T^2) := by fun_prop
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp
    (hw.intervalIntegrable (μ := volume) 0 T)
  apply (Integrable.comp_fst hi μ).mono
  · exact (measurable_uncurry_of_continuous_of_measurable
      (fun a => hw.mul ((D a).continuous_autocorrelation x))
      (fun t => measurable_const.mul (hm t))).aestronglyMeasurable
  refine ae_of_all _ fun ⟨t,a⟩ => ?_
  simp only [Function.uncurry,norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  rw [Real.norm_eq_abs]
  exact ((D a).autocorrelation_bound x t).trans_eq (by rw [hx,one_pow])

omit [CompleteSpace E] in
theorem weighted_integrable (hT : 0 < T) : IntervalIntegrable
    (fun t => 2*(T-t)/T^2 * ∫ a, (D a).autocorrelation x t ∂μ) volume 0 T := by
  simp_rw [← integral_const_mul]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
    (weighted_product hx hm hT).integral_prod_left

theorem orbit_mean_integrable (hT : 0 < T) :
    Integrable (fun a => ‖(D a).mean 0 T x‖^2) μ := by
  simp_rw [← Block.triangular_mean,triangular,intervalIntegral.integral_of_le hT.le]
  exact (weighted_product hx hm hT).integral_prod_right

/-- Fubini and the time-difference identity on each orbit. -/
theorem triangular_integral (hT : 0 < T) :
    triangular (fun t => ∫ a, (D a).autocorrelation x t ∂μ) T =
      ∫ a, ‖(D a).mean 0 T x‖^2 ∂μ := by
  simp_rw [← Block.triangular_mean,triangular,intervalIntegral.integral_of_le hT.le,
    ← integral_const_mul]
  exact integral_integral_swap (weighted_product hx hm hT)

/-- No uniform convergence rate in the parameter is needed. -/
theorem projection_integral :
    Tendsto (triangular (fun t => ∫ a, (D a).autocorrelation x t ∂μ)) atTop
      (𝓝 (∫ a, (D a).memory x ∂μ)) := by
  have hl : Tendsto (fun T : ℝ => ∫ a, ‖(D a).mean 0 T x‖^2 ∂μ) atTop
      (𝓝 (∫ a, (D a).memory x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      ((eventually_gt_atTop (0:ℝ)).mono fun _ ht =>
        (orbit_mean_integrable hx hm ht).aestronglyMeasurable) ?_
      (integrable_const _) (ae_of_all _ fun a => ?_)
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
      refine ae_of_all _ fun a => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (norm_nonneg _) (((D a).mean_bound ht x).trans_eq hx)
    · have h : Tendsto (fun T : ℝ => (D a).mean 0 T x) atTop (𝓝 ((D a).conserved x)) :=
        (D a).mean_ergodic (a := fun _ => 0) (b := id)
          (by simp only [sub_zero]; exact tendsto_id) x
      exact h.norm.pow 2
  exact hl.congr' ((eventually_gt_atTop (0:ℝ)).mono
    fun T ht => (triangular_integral hx hm ht).symm)

end Mbl.Counting.Escape
