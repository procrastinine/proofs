import Kpz.Profile.WaveFrequencyCoefficient

/-!
# A square-root test of the frequency law

Subtracting the linear growth leaves a bounded continuous test.
Weak convergence of the rescaled laws and convergence of their first
absolute moments therefore suffice to pass the two-row inequality
to the limit.
-/

noncomputable section

open Real Matrix MeasureTheory Filter Set
open scoped Topology ENNReal

namespace Kpz.Profile

open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G : ℝ → ℝ} {μ ν : ProbabilityMeasure ℝ}

open scoped BoundedContinuousFunction

namespace Frequency

lemma sqrt_bounds (β x : ℝ) :
    0 ≤ Real.sqrt (1+β^2*x^2) - |β| * |x| ∧
    Real.sqrt (1+β^2*x^2) - |β| * |x| ≤ 1 := by
  have h : (|β| * |x|)^2 = β^2*x^2 := by rw [mul_pow,sq_abs,sq_abs]
  constructor
  · rw [sub_nonneg,Real.le_sqrt (by positivity) (by positivity),h]
    linarith
  rw [sub_le_iff_le_add,Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  nlinarith [mul_nonneg (abs_nonneg β) (abs_nonneg x)]

def sqrtCorrection (β : ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : ℝ => Real.sqrt (1+β^2*x^2) - |β| * |x|) (by fun_prop) 1
    (fun x => by rw [Real.norm_of_nonneg (sqrt_bounds β x).1]; exact (sqrt_bounds β x).2)

lemma sqrt_add (β x : ℝ) :
    Real.sqrt (1+β^2*x^2) = |β| * |x| + sqrtCorrection β x :=
  (add_sub_cancel _ _).symm

lemma sqrt_integrable {S : Measure ℝ} [IsFiniteMeasure S] (hi : Integrable abs S) (β : ℝ) :
    Integrable (fun x => Real.sqrt (1+β^2*x^2)) S := by
  simp_rw [sqrt_add β]
  exact (hi.const_mul _).fun_add ((sqrtCorrection β).integrable (μ := S))

lemma sqrt_integral {S : Measure ℝ} [IsFiniteMeasure S] (hi : Integrable abs S) (β : ℝ) :
    (∫ x, Real.sqrt (1+β^2*x^2) ∂S) =
      |β| * freqMoment S 1 + ∫ x, sqrtCorrection β x ∂S := by
  simp_rw [sqrt_add β]
  rw [integral_add (hi.const_mul _) ((sqrtCorrection β).integrable (μ := S)),integral_const_mul]
  simp only [freqMoment,Real.rpow_one]

lemma sqrt_integral_le (hi : Integrable abs (μ : Measure ℝ)) (β : ℝ) :
    (∫ x, Real.sqrt (1+β^2*x^2) ∂μ) ≤ |β| * freqMoment μ 1 + 1 := by
  rw [sqrt_integral hi β]
  refine add_le_add le_rfl ((integral_mono ((sqrtCorrection β).integrable (μ := (μ : Measure ℝ)))
    (integrable_const (1:ℝ)) (fun x => (sqrt_bounds β x).2)).trans_eq ?_)
  simp

lemma sqrt_scaled (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (β k : ℝ) :
    (∫ x, Real.sqrt (1+(β/|k|^(3/2:ℝ))^2*x^2) ∂Sk q k) =
      |β| * (freqMoment (Sk q k) 1 / |k|^(3/2:ℝ)) +
        ∫ x, sqrtCorrection β x ∂rescaledFrequency hH h0 ht k := by
  have := (swapBond d).Sk_prob hH h0 ht k
  have hi := integrable_abs_of_ward (Ik_univ hH h0 ht k) (Sk_ward hH h0 ht k)
  rw [sqrt_integral hi,abs_div,abs_of_nonneg (by positivity : 0 ≤ |k|^(3/2:ℝ)),
    div_mul_eq_mul_div₀,mul_div_assoc]
  congr 1
  change _ = ∫ x, sqrtCorrection β x ∂(Sk q k).map ((|k|^(3/2:ℝ))⁻¹ * ·)
  rw [integral_map (by fun_prop) (sqrtCorrection β).continuous.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with x
  change Real.sqrt (1+(β/|k|^(3/2:ℝ))^2*x^2) - |β/|k|^(3/2:ℝ)| * |x| =
    Real.sqrt (1+β^2*((|k|^(3/2:ℝ))⁻¹*x)^2) - |β| * |(|k|^(3/2:ℝ))⁻¹*x|
  rw [abs_div,abs_mul,abs_inv,div_eq_mul_inv,div_eq_mul_inv,mul_pow,mul_pow]
  ring_nf

end Frequency

theorem StrongLimit.frequency_moment_limit (h : StrongLimit q G) (hd : 2 ≤ d)
    (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    (hμ : FrequencyLaw G μ) {p : ℝ} (hp : 0 < p) (hp' : p < 4/3) :
    Tendsto (fun k => freqMoment (Sk q k) p / |k|^(3*p/2))
      (𝓝[≠] 0) (𝓝 (freqMoment μ p)) := by
  obtain ⟨C,η,_,hη,he⟩ := h.frequency_moment_rate hd hH h0 ht hμ hp hp'
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hpow : Tendsto (fun k : ℝ => C*|k|^η) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous (fun k : ℝ => C*|k|^η) :=
      continuous_const.mul (continuous_abs.rpow_const (fun _ => Or.inr hη.le))
    simpa only [abs_zero,Real.zero_rpow hη.ne',mul_zero] using
      (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hpow
  filter_upwards [self_mem_nhdsWithin] with k hk
  rw [Real.norm_eq_abs]
  exact he k hk

theorem StrongLimit.frequency_test (h : StrongLimit q G) (hd : 2 ≤ d)
    (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    (hμ : FrequencyLaw G μ) (β : ℝ) :
    Tendsto (fun k => ∫ x, Real.sqrt (1+(β/|k|^(3/2:ℝ))^2*x^2) ∂Sk q k)
      (𝓝[≠] 0) (𝓝 (∫ x, Real.sqrt (1+β^2*x^2) ∂μ)) := by
  have hi : Integrable abs (μ : Measure ℝ) := by
    simpa only [Real.rpow_one] using
      (h.frequency_moment hd hH h0 ht hμ zero_lt_one (by norm_num)).1
  obtain ⟨ν,hν,hv⟩ := h.frequency_law hd hH h0 ht
  obtain rfl := hν.unique hμ
  have hm := h.frequency_moment_limit hd hH h0 ht hν zero_lt_one (by norm_num)
  rw [mul_one] at hm
  simp_rw [Frequency.sqrt_scaled hH h0 ht]
  rw [Frequency.sqrt_integral hi β]
  exact (hm.const_mul |β|).add
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hv (Frequency.sqrtCorrection β))

end Kpz.Profile
