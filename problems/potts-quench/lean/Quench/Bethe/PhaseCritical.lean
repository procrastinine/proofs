module

public import Quench.Bethe.Strip

/-!
# The critical hypotheses for the rapidity estimate
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Bethe

open MeasureTheory Set Real
open scoped ComplexConjugate


variable {γ a : ℝ}

theorem strip_angle (hg : 0 < γ) (ha : 0 < a) (hb : 2*γ*a ≤ π) :
    |π-2*γ*a| < π := by
  rw [abs_of_nonneg (sub_nonneg.mpr hb)]
  exact sub_lt_self _ (by positivity)

theorem phase_wave (hg : 0 < γ) (a : ℝ) :
    phaseDensity γ a = fun x => γ/π * Strip.wave (π-2*γ*a) (2*γ*x) := by
  ext x
  simp only [phaseDensity,hg.ne',ite_false, Strip.wave,sin_pi_sub,cos_pi_sub,← sub_eq_add_neg]
  rw [div_mul_div_comm]

theorem phase_slope (hg : 0 < γ) (ha : 0 < a) (hb : 2*γ*a ≤ π) (x : ℝ) :
    HasDerivAt (phaseDensity γ a)
      (γ/π * (Strip.slope (π-2*γ*a) (2*γ*x) * (2*γ))) x := by
  rw [phase_wave hg]
  simpa only [Function.comp_def,mul_one] using
    ((Strip.wave_deriv (strip_angle hg ha hb) (2*γ*x)).comp x
      ((hasDerivAt_id' x).const_mul (2*γ))).const_mul (γ/π)

theorem phase_slope_bound (hg : 0 < γ) (ha : 0 < a) (hb : 2*γ*a ≤ π) :
    ∃ C : ℝ, ∀ x, ‖deriv (phaseDensity γ a) x‖ ≤ C * (cosh (2*γ*x))⁻¹ := by
  refine ⟨γ/π * (Strip.gap (π-2*γ*a) ^ 2)⁻¹ * (2*γ),fun x => ?_⟩
  rw [(phase_slope hg ha hb x).deriv, norm_mul,norm_mul,norm_of_nonneg
    (show 0 ≤ γ/π by positivity),norm_of_nonneg (show 0 ≤ 2*γ by positivity)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Strip.slope_bound (strip_angle hg ha hb) le_rfl (2*γ*x)) (by positivity))
    (by positivity)).trans_eq (by ring)

theorem phase_regular (hg : 0 ≤ γ) (ha : 0 < a) (hb : 2*γ*a ≤ π) :
    Integrable (deriv (phaseDensity γ a)) ∧
      Integrable (fun x => x * deriv (phaseDensity γ a) x) := by
  rcases hg.eq_or_lt with h|h
  · rw [← h,phaseDensity_zero]
    exact ⟨rational_slope ha,rational_moment ha⟩
  obtain ⟨C,hC⟩ := phase_slope_bound h ha hb
  have hd : Measurable (deriv (phaseDensity γ a)) := measurable_deriv _
  refine ⟨((Strip.sech_integrable (show 0 < 2*γ by positivity)).const_mul C).mono'
      hd.aestronglyMeasurable (.of_forall hC),?_⟩
  refine ((Strip.sech_moment (show 0 < 2*γ by positivity)).norm.const_mul C).mono'
    (measurable_id.mul hd).aestronglyMeasurable ?_
  filter_upwards with x
  simp only [norm_mul,norm_of_nonneg (inv_nonneg.mpr (cosh_pos _).le)]
  exact (mul_le_mul_of_nonneg_left (hC x) (norm_nonneg x)).trans_eq (by ring)

theorem phase_critical
    (d : Dressing (phaseDensity γ (1/2)) (phaseDensity γ 1) (phaseP γ))
    (hg : 0 ≤ γ) (he : γ ≤ π/2) :
    CriticalKernel (phaseDensity γ (1/2)) (phaseDensity γ 1) (smoothing (phaseP γ))
      ((π-2*γ)/(2*(π-γ))) := by
  have hp := phaseP_integrable hg he
  have hi := phase_regular (phaseP_range hg he).1 (by norm_num) (phaseP_range hg he).2
  refine ⟨d.bare.integral,d.scattering.integral,phaseDensity_even _ _,d.dressed,
    smoothing_diff hp,smoothing_even (phaseP_even γ),smoothing_integrable hp,?_,
    smoothing_deriv_integrable hp,smoothing_moment hp (phaseP_diff hg he) hi.1 hi.2⟩
  rw [smoothing_mass hp,phaseP_mass hg he,div_div, mul_comm (π-γ)]

end Quench.Bethe
end
