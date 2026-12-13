import Kpz.Profile.WaveStepPrimitive
import Kpz.Profile.WaveStepSobolev
import Kpz.Profile.WaveFrequencyFraction

/-!
# Integrated response on one side of the initial jump

The first signed spatial coefficient is the value of the current
covariance at zero. The decay of the step makes it integrable, so
the primitive relation identifies its mass on the positive half-line.
-/

noncomputable section

open Real Matrix MeasureTheory Filter Set FourierTransform
open scoped Topology ENNReal

namespace Kpz.Profile.Step

open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G : ℝ → ℝ} {μ : ProbabilityMeasure ℝ}

lemma momentNormalizer_one : momentNormalizer 1 = π/2 := by
  rw [momentNormalizer,← sincSquare_mass]
  refine setIntegral_congr_fun measurableSet_Ioi fun p hp => ?_
  have h : 0 < p := hp
  rw [fractionalKernel,weight,abs_of_pos h,show (-1-1:ℝ) = -2 by norm_num,
    Real.rpow_neg h.le,Real.rpow_two,sincSquare,div_eq_mul_inv]

lemma gamma_origin (he : Function.Even G) : gamma G 0 = momentCoefficient G 1 := by
  rw [gamma_half he,momentCoefficient,momentNormalizer_one]
  simp only [zero_mul,cos_zero,one_mul,response,sub_sub_cancel]
  rw [Nonlinear.weight_cancel G]
  ring

lemma first_frequency (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (ht : trace q = 0) (hμ : FrequencyLaw G μ) :
    Integrable (fun x : ℝ => |x|) (μ : Measure ℝ) := by
  simpa only [Real.rpow_one] using
    (h.frequency_moment hd hH h0 ht hμ zero_lt_one (by norm_num)).1

theorem profile_integrable (h : Integrable (fun x : ℝ => |x|) (μ : Measure ℝ)) :
    Integrable (profile μ) := by
  have h₁ : IntegrableOn (profile μ) (Ioc 0 1) := (profile_interval μ 0 1).1
  let C := 880 * (∫ ω, |ω| ∂(μ : Measure ℝ)) / π
  have h₂ : IntegrableOn (profile μ) (Ioi 1) := by
    refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(3/2:ℝ)< -1)
      (show (0:ℝ)<1 by norm_num)).const_mul C).mono'
        (profile_measurable μ).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : 0 < x := zero_lt_one.trans hx
    rw [Real.norm_eq_abs,Real.rpow_neg hx'.le,← div_eq_mul_inv,le_div_iff₀ (by positivity),
      mul_comm]
    have he := weighted_profile μ h x
    rwa [abs_of_pos hx'] at he
  have hf : IntegrableOn (profile μ) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ)≤1)]
    exact h₁.union h₂
  refine (even_integrable hf.abs).mono' (profile_measurable μ).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs]
  rcases abs_cases x with ⟨hx,_⟩|⟨hx,_⟩
  · rw [hx]
  rw [hx,profile_odd,abs_neg]

theorem profile_mass (hc : Continuous G) (he : Function.Even G)
    (hi : Integrable G) (hμ : FrequencyLaw G μ) (hg : Integrable (gamma G))
    (hp : Integrable (profile μ)) :
    2 * (∫ x in Ioi (0:ℝ), profile μ x) = gamma G 0 := by
  have h₀ : Tendsto (gamma G) atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (f' := fun x => -2 * profile μ x)
      (a := 0) (fun _ hx => gamma_derivative hc he hi hμ (mem_Ioi.mp hx).ne')
      (hp.const_mul (-2)).integrableOn hg.integrableOn
  have h₁ := intervalIntegral_tendsto_integral_Ioi 0 hp.integrableOn
    (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop)
  have h₂ := ((tendsto_const_nhds (x := gamma G 0)).sub h₀).div_const 2
  have heq := tendsto_nhds_unique
    (h₁.congr' (.of_forall (profile_primitive hc he hi hμ 0))) h₂
  linarith

end Kpz.Profile.Step
