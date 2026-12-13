module

public import Mbl.Counting.Escape.ProjectionIntegral
public import Mbl.Counting.Escape.Sliding

/-!
# Uniform control of translated observation windows

For a real autocorrelation, the square of a mean on any translated
interval is bounded by the triangular mean of the same length starting
at zero. The same bound holds after integrating over an arbitrary
distribution of unitary groups. Thus one integral over angles at time
zero controls the supremum over all starting times.
-/

@[expose] public section

noncomputable section

namespace Mbl.Counting.Escape

open MeasureTheory Filter Mbl.Limits
open scoped Topology InnerProductSpace

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {D : Ω → Dynamics E} {x : E} {T : ℝ}

theorem moving_auto_sq (U : Dynamics E) (hx : ‖x‖ = 1) (u T : ℝ) :
    moving (U.autocorrelation x) u T ^ 2 ≤ ‖U.mean 0 T x‖^2 := by
  have he : moving (U.autocorrelation x) u T = (⟪x,U.mean u (u+T) x⟫_ℂ).re := by
    rw [moving,U.mean_inner,add_sub_cancel_left,
      Complex.smul_re,← Complex.reCLM_apply,
      ← Complex.reCLM.intervalIntegral_comp_comm
        ((continuous_const.inner (𝕜 := ℂ) (U.continuous x)).intervalIntegrable _ _)]
    rfl
  rw [he,← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _)
    ((Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans_eq ?_)) 2
  rw [translate_mean,LinearIsometryEquiv.norm_map,hx,one_mul]

variable (hx : ‖x‖ = 1) (hm : ∀ t, Measurable (fun a => (D a).autocorrelation x t))
include hx hm

omit [CompleteSpace E] in
private theorem moving_product (u T : ℝ) :
    Integrable (Function.uncurry (fun t a => (D a).autocorrelation x t))
      ((volume.restrict (Set.Ioc u (u+T))).prod μ) := by
  have h := measurable_uncurry_of_continuous_of_measurable
    (u := fun t a => (D a).autocorrelation x t) (fun a => (D a).continuous_autocorrelation x) hm
  refine Integrable.of_bound h.aestronglyMeasurable 1 (ae_of_all _ fun ⟨t,a⟩ => ?_)
  rw [Real.norm_eq_abs]
  exact ((D a).autocorrelation_bound x t).trans_eq (by rw [hx,one_pow])

omit [CompleteSpace E] in
theorem moving_integrable (u T : ℝ) :
    IntegrableOn (fun t => ∫ a, (D a).autocorrelation x t ∂μ) (Set.Ioc u (u+T)) :=
  (moving_product hx hm u T).integral_prod_left

omit [CompleteSpace E] in
theorem moving_integral (u : ℝ) (hT : 0 < T) :
    moving (fun t => ∫ a, (D a).autocorrelation x t ∂μ) u T =
      ∫ a, moving ((D a).autocorrelation x) u T ∂μ := by
  simp only [moving,intervalIntegral.integral_of_le (show u ≤ u+T by linarith)]
  rw [integral_const_mul,integral_integral_swap (moving_product hx hm u T)]

/-- The bound has no loss from averaging over parameters, including
when the parameter is a twist angle or a disorder sample. -/
theorem moving_sq (u : ℝ) (hT : 0 < T) :
    moving (fun t => ∫ a, (D a).autocorrelation x t ∂μ) u T ^ 2 ≤
      triangular (fun t => ∫ a, (D a).autocorrelation x t ∂μ) T := by
  rw [moving_integral hx hm u hT,triangular_integral hx hm hT]
  let f := fun a => moving ((D a).autocorrelation x) u T
  let m := ∫ a, f a ∂μ
  have hi : Integrable f μ := by
    unfold f
    simp only [moving,intervalIntegral.integral_of_le (show u ≤ u+T by linarith)]
    exact (moving_product hx hm u T).integral_prod_right.const_mul _
  have h := integral_mono (μ := μ)
    ((hi.const_mul (2*m)).sub (integrable_const (m^2)))
    (orbit_mean_integrable hx hm hT) (fun a => by
      change 2*m*f a - m^2 ≤ _
      have h₁ : f a ^2 ≤ ‖(D a).mean 0 T x‖^2 := moving_auto_sq (D a) hx u T
      nlinarith [sq_nonneg (m - f a)])
  simp only [Pi.sub_apply] at h
  rw [integral_sub (hi.const_mul _) (integrable_const _),integral_const_mul,
    integral_const,probReal_univ,one_smul] at h
  change m^2 ≤ _
  change 2*m*m-m^2 ≤ _ at h
  linarith

end Mbl.Counting.Escape
