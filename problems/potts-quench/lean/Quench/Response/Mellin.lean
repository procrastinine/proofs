module

public import Quench.Response.TimeLaplace

/-!
# Power integrals on the half-line

The spatial and spectral descriptions of the response lead respectively to complex
Laplace integrals and a real Stieltjes integral. We derive both from the gamma integral.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory Topology Complex

namespace Quench

variable {x r : ℝ}

theorem power_decay_integral (hx : 0 < x) (hr : 0 < r) :
    ∫ y in Ioi (0:ℝ), y ^ (x-1) * decay r y = r ^ (-x) * Real.Gamma x := by
  simp only [decay, neg_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hx hr, one_div,
    Real.inv_rpow hr.le, Real.rpow_neg hr.le]

theorem power_decay_integrable (hx : 0 < x) (hr : 0 < r) :
    IntegrableOn (fun y : ℝ => y ^ (x-1) * decay r y) (Ioi 0) volume := by
  by_contra hn
  have hp := mul_pos (Real.rpow_pos_of_pos hr (-x)) (Real.Gamma_pos_of_pos hx)
  rw [← power_decay_integral hx hr, integral_undef hn] at hp
  exact lt_irrefl _ hp

theorem power_exponentialOrder (hx : 0 < x) :
    ExponentialOrder (fun t : ℝ => (↑(t ^ (x-1)) : ℂ)) := by
  intro r hr
  have hi : IntegrableOn (fun t : ℝ => (↑(t ^ (x-1) * decay r t) : ℂ)) (Ioi 0) volume :=
    Integrable.ofReal (power_decay_integrable hx hr)
  simpa only [ofReal_mul, mul_comm (↑(decay r _) : ℂ)] using hi

theorem power_complex_integral (hx : 0 < x) {z : ℂ} (hz : 0 < z.re) :
    ∫ y in Ioi (0:ℝ), exp (-z * y) * ↑(y ^ (x-1)) =
      z ^ (↑(-x) : ℂ) * ↑(Real.Gamma x) := by
  let f := fun t : ℝ => (↑(t ^ (x-1)) : ℂ)
  have hc : ContinuousOn f (Ioi 0) := by
    intro y hy
    exact (continuous_ofReal.continuousAt.comp
      (continuousAt_id.rpow_const (Or.inl (ne_of_gt hy)))).continuousWithinAt
  have h : ∀ w : ℂ, 0 < w.re → complexTime f w = w ^ (↑(-x) : ℂ) * ↑(Real.Gamma x) := by
    refine analytic_eq_right (complexTime_analytic hc (power_exponentialOrder hx)) ?_ ?_
    · intro w hw
      exact (analyticAt_id.cpow analyticAt_const
        (mem_slitPlane_iff.mpr (Or.inl hw))).fun_mul analyticAt_const
    · intro r hr
      rw [complexTime_real, timeLaplace, ← ofReal_cpow hr.le, ← ofReal_mul,
        ← power_decay_integral hx hr, ← integral_complex_ofReal]
      simp only [f, ofReal_mul, mul_comm (↑(decay r _) : ℂ)]
  rw [← h z hz, complexTime]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  simp only [max_eq_left (le_of_lt hy), f]

theorem power_complex_integrable (hx : 0 < x) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun y : ℝ => exp (-z * y) * ↑(y ^ (x-1))) (Ioi 0) volume := by
  refine (Integrable.norm (power_decay_integrable hx hz)).mono' (by fun_prop) ?_
  refine ae_of_all _ fun y => ?_
  simp only [norm_mul, norm_exp, mul_re, neg_re, ofReal_re, ofReal_im, mul_zero, sub_zero,
    norm_real, Real.norm_of_nonneg (decay_pos _ _).le]
  exact (mul_comm _ _).le

/-- The Stieltjes integral needed after taking a Laplace transform in time. -/
theorem stieltjes_power (hx : 0 < x) (hx' : x < 1) (hr : 0 < r) :
    ∫ y in Ioi (0:ℝ), y ^ (x-1) / (r+y) =
      Real.Gamma x * (r ^ (x-1) * Real.Gamma (1-x)) := by
  let F := fun u y : ℝ => y ^ (x-1) * decay u y * decay r u
  let ν := volume.restrict (Ioi (0 : ℝ))
  have hf : Measurable (Function.uncurry F) := by unfold Function.uncurry F decay; fun_prop
  have hr' := sub_pos.mpr hx'
  have hL {u : ℝ} (hu : 0 < u) :
      ∫ y, F u y ∂ν = Real.Gamma x * (u ^ (1-x-1) * decay r u) := by
    unfold F ν
    rw [integral_mul_const, power_decay_integral hx hu, show 1-x-1 = -x by ring]
    ring
  have hR {y : ℝ} (hy : 0 < y) : ∫ u, F u y ∂ν = y ^ (x-1) / (r+y) := by
    have he : (fun u => F u y) = (fun u => y ^ (x-1) * decay (r+y) u) := by
      ext1 u
      unfold F decay
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    unfold ν
    rw [he, integral_const_mul, decay_integral (add_pos hr hy)]
    simp [decay, div_eq_mul_inv]
  have hi : Integrable (Function.uncurry F) (ν.prod ν) := by
    apply (integrable_prod_iff hf.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact Integrable.mul_const (power_decay_integrable hx hu) (decay r u)
    · refine (Integrable.const_mul (power_decay_integrable hr' hr) (Real.Gamma x)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [← hL hu]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      exact (Real.norm_of_nonneg (mul_nonneg
        (mul_nonneg (Real.rpow_nonneg (le_of_lt hy) _) (decay_pos _ _).le)
        (decay_pos _ _).le)).symm
  calc
    _ = ∫ y, ∫ u, F u y ∂ν ∂ν := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      exact (hR hy).symm
    _ = ∫ u, ∫ y, F u y ∂ν ∂ν := (integral_integral_swap hi).symm
    _ = ∫ u, Real.Gamma x * (u ^ (1-x-1) * decay r u) ∂ν := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact hL hu
    _ = _ := by
      unfold ν
      rw [integral_const_mul, power_decay_integral hr' hr, show -(1-x) = x-1 by ring]

end Quench
end
