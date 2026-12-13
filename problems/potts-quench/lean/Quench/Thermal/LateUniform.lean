module

public import Quench.Thermal.LateWave

/-!
# An exponentially accurate late expansion at every momentum

The pointwise estimate on the spatial slice can be integrated without
a loss in exponential rate. The resulting constants are independent
of momentum, including through the crossover to the uniform mode.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Real
namespace Quench.Thermal

variable {x u v r t T κ b y : ℝ}


theorem section_remainder (hx : 0 < x) (hx' : x < 1) (κ : ℝ) (hu : 1 ≤ u) :
    |sectionMode x κ u - 2*lateSlice x κ u| ≤ edgeConstant x * decay (x+1) u := by
  have hh := mul_le_mul_of_nonneg_left (section_error hx hx' κ hu) (exp_pos (-(x*u))).le
  have he : exp (-(x*u)) * (exp (x*u) * sectionMode x κ u -
      2*(front κ u + edgeSignal x κ u)) = sectionMode x κ u - 2*lateSlice x κ u := by
    rw [mul_sub,← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul,lateSlice,neg_mul]
    ring
  rw [← he,abs_mul,abs_of_pos (exp_pos _)]
  refine hh.trans_eq ?_
  rw [mul_left_comm,← exp_add,decay,show -(x*u)+-u=-(x+1)*u by ring]

def lateError (x : ℝ) := edgeConstant x / (2*(x+1))

theorem lateError_pos (hx : 0 < x) (hx' : x < 1) : 0 < lateError x :=
  div_pos (edgeConstant_pos hx hx') (by positivity)

theorem profile_late_uniform (hx : 0 < x) (hx' : x < 1) (κ : ℝ) (ht : 1 ≤ t) :
    |mass x^2/4 * exp (x*t) * profile x (κ,t) - lateWave x κ t| ≤
      lateError x * exp (-t) := by
  have hp := zero_le_one.trans ht
  have hc : 0 < x+1 := by positivity
  have hi := ((lateSlice_integrable hx κ).mono_set (Ioi_subset_Ioi hp)).const_mul (2:ℝ)
  have hh := integral_error measurableSet_Ioi (section_measurable x κ) hi
    ((decay_integrable hc t).const_mul (edgeConstant x)) (fun _ hu =>
      section_remainder hx hx' κ (ht.trans (mem_Ioi.mp hu).le))
  rw [integral_const_mul,lateSlice_integral hx κ hp,integral_const_mul,decay_integral hc] at hh
  have hm := mass_pos hx hx'
  have he : mass x^2/4 * exp (x*t) * profile x (κ,t) - lateWave x κ t =
      exp (x*t)/2 * ((∫ u in Ioi t, sectionMode x κ u) - 2*(exp (-x*t)*lateWave x κ t)) := by
    rw [profile_integral hx hx',abs_of_nonneg hp,neg_mul,exp_neg]
    field_simp
    ring
  rw [he,abs_mul,abs_of_pos (by positivity : 0 < exp (x*t)/2)]
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq ?_
  have h₁ : exp (x*t) * decay (x+1) t = exp (-t) := by
    rw [decay,← exp_add,show x*t+-(x+1)*t = -t by ring]
  rw [lateError,← h₁,div_mul_eq_div_div]
  ring

theorem profile_late_remainder (hx : 0 < x) (hx' : x < 1) (K : ℝ → ℝ) :
    Tendsto (fun t => mass x^2/4 * exp (x*t) * profile x (K t,t) - lateWave x (K t) t)
      atTop (𝓝 0) := by
  have h := tendsto_exp_neg_atTop_nhds_zero.const_mul (lateError x)
  rw [mul_zero] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards [eventually_ge_atTop 1] with t ht
  exact profile_late_uniform hx hx' (K t) ht

end Quench.Thermal
end
