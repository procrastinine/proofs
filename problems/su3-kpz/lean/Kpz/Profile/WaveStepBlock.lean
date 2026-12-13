import Kpz.Profile.WaveStepOrientation
import Kpz.Profile.WaveStepExchange
import Kpz.Profile.WaveFrequencyCoefficient

/-!
# The minimum of the integrated variance

The derivative of |x| + Γ(x) on the positive half-line is the
retained step. Integrating the lower bound for the step gives
a strict minimum at zero. The upper bound follows from the
strict maximum at zero of the current covariance.
-/

noncomputable section

open Real Matrix MeasureTheory Filter Set FourierTransform
open scoped Topology ENNReal

namespace Kpz.Profile.Step

open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G : ℝ → ℝ} {μ : ProbabilityMeasure ℝ}

def radiusFactor : ℝ := 2 * momentNormalizer (2/3) / (3 * momentNormalizer 1)

def signConstant : ℝ := min 1 radiusFactor / 800

def variance (G : ℝ → ℝ) (x : ℝ) := |x| + gamma G x

lemma signConstant_pos : 0 < signConstant := by
  have h := momentNormalizer_pos (by norm_num : (0:ℝ) < 2/3) (by norm_num)
  have h' := momentNormalizer_pos (by norm_num : (0:ℝ) < 1) (by norm_num)
  unfold signConstant radiusFactor
  positivity

lemma variance_even (G : ℝ → ℝ) : Function.Even (variance G) := by
  intro x
  rw [variance,variance,abs_neg,gamma_even G]

lemma variance_deriv (hc : Continuous G) (he : Function.Even G)
    (hi : Integrable G) (hμ : FrequencyLaw G μ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (variance G) (1 - 2*profile μ x) x := by
  have hh := (hasDerivAt_id' x).add (gamma_derivative hc he hi hμ hx.ne')
  rw [neg_mul,← sub_eq_add_neg] at hh
  apply hh.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hx] with y hy
  rw [variance,abs_of_pos hy]
  rfl

lemma variance_primitive (hc : Continuous G) (he : Function.Even G)
    (hi : Integrable G) (hμ : FrequencyLaw G μ) {x : ℝ} (hx : 0 ≤ x) :
    (∫ y in (0:ℝ)..x, 1-2*profile μ y) = variance G x - variance G 0 := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((profile_interval μ 0 x).const_mul 2),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,smul_eq_mul,profile_primitive hc he hi hμ,
    variance,variance,abs_of_nonneg hx,abs_zero]
  ring

theorem gamma_strict (hc : Continuous G) (hi : Integrable G) (hn : ∀ p, 0 ≤ G p)
    (h₀ : 0 < G 0) {x : ℝ} (hx : 0 < x) : gamma G x < gamma G 0 := by
  have hf : Integrable (fun p => cos (x*p)*G p) := hi.bdd_mul (c := 1) (by fun_prop)
    (.of_forall fun p => by rw [Real.norm_eq_abs];exact abs_cos_le_one _)
  have he : ∀ᶠ p in 𝓝[>] (0:ℝ), 0 < G p ∧ x*p < π := by
    apply (Filter.Eventually.and _ _).filter_mono nhdsWithin_le_nhds
    · exact hc.continuousAt.eventually (lt_mem_nhds h₀)
    exact ((continuous_const.mul continuous_id).continuousAt (x := (0:ℝ))).eventually
      (gt_mem_nhds (by simpa using Real.pi_pos))
  obtain ⟨p,⟨hp,hp'⟩,hp₀⟩ := (he.and self_mem_nhdsWithin).exists
  have hl := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hp'.le
    (show 0 < x*p from mul_pos hx hp₀)
  rw [cos_zero] at hl
  have h : 0 < ∫ p, G p - cos (x*p)*G p := by
    refine integral_pos_of_integrable_nonneg_ne_zero (by fun_prop) (hi.sub' hf) ?_
      (x := p) (sub_pos.mpr (mul_lt_of_lt_one_left hp hl)).ne'
    intro y
    exact sub_nonneg.mpr (mul_le_of_le_one_left (hn y) (cos_le_one _))
  rw [integral_sub hi hf] at h
  simp only [gamma_eq,zero_mul,cos_zero,one_mul]
  exact div_lt_div_of_pos_right (sub_pos.mp h) pi_pos

theorem retained_physical (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (ht : trace q = 0) (hμ : FrequencyLaw G μ) {x : ℝ} (hx : 0 < x) :
    2*signConstant*x/(x+momentCoefficient G 1) ≤ 1-2*profile μ x ∧
      1-2*profile μ x ≤ 2-2*signConstant := by
  have hi : Integrable radius (μ : Measure ℝ) :=
    (h.frequency_moment hd hH h0 ht hμ (by norm_num : (0:ℝ)<2/3) (by norm_num)).1
  have hm := h.momentCoefficient_frequency hd hH h0 ht hμ zero_lt_one (by norm_num)
  rw [mul_one] at hm
  change momentCoefficient G 1 = radiusFactor * (∫ ω, radius ω ∂(μ : Measure ℝ)) at hm
  have hp := h.momentCoefficient_pos hd hH h0 ht zero_lt_one (by norm_num)
  have hz : 0 ≤ ∫ ω, radius ω ∂(μ : Measure ℝ) := integral_nonneg radius_nonneg
  constructor
  · refine le_trans ?_ (retained_lower μ hi hx)
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have h₁ := mul_le_mul_of_nonneg_right (min_le_left (1:ℝ) radiusFactor) hx.le
    have h₂ := mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) radiusFactor) hz
    rw [← hm] at h₂
    unfold signConstant
    nlinarith [mul_le_mul_of_nonneg_right (add_le_add h₁ h₂) hx.le]
  refine (retained_upper μ hx).trans ?_
  unfold signConstant
  linarith [min_le_left (1:ℝ) radiusFactor]

theorem variance_growth (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (ht : trace q = 0) (hμ : FrequencyLaw G μ) {u x : ℝ}
    (hu : 0 ≤ u) (hx : u ≤ x) :
    signConstant*(x^2-u^2)/(x+momentCoefficient G 1) ≤ variance G x - variance G u := by
  have hi := h.integrable hd hH h0 ht
  have he := h.even hd hH h0 ht
  have hp := h.momentCoefficient_pos hd hH h0 ht zero_lt_one (by norm_num)
  have hj (a b : ℝ) : IntervalIntegrable (fun y => 1-2*profile μ y) volume a b :=
    intervalIntegrable_const.sub ((profile_interval μ _ _).const_mul _)
  have hv : variance G x - variance G u = ∫ y in u..x, 1-2*profile μ y := by
    rw [← intervalIntegral.integral_interval_sub_left (hj 0 x) (hj 0 u),
      variance_primitive h.continuous he hi hμ (hu.trans hx),
      variance_primitive h.continuous he hi hμ hu]
    ring
  rw [hv]
  have hf : IntervalIntegrable (fun y => 2*signConstant/(x+momentCoefficient G 1)*y)
      volume u x := (by fun_prop : Continuous
        (fun y => 2*signConstant/(x+momentCoefficient G 1)*y)).intervalIntegrable _ _
  refine le_trans (b := ∫ y in u..x, 2*signConstant/(x+momentCoefficient G 1)*y)
    ?_ (intervalIntegral.integral_mono_on_of_le_Ioo hx hf (hj _ _) ?_)
  · rw [intervalIntegral.integral_const_mul,integral_id]
    exact le_of_eq (by ring)
  intro y hy
  have hy' := hu.trans_lt hy.1
  have h' := (retained_physical h hd hH h0 ht hμ hy').1
  rw [div_mul_eq_mul_div]
  have := signConstant_pos
  exact le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by linarith [hy.2])) h'

theorem variance_minimum (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (ht : trace q = 0) (hμ : FrequencyLaw G μ) {x : ℝ} (hx : 0 < x) :
    signConstant*x^2/(x+momentCoefficient G 1) ≤ variance G x - variance G 0 ∧
      variance G x - variance G 0 < x := by
  constructor
  · simpa using variance_growth h hd hH h0 ht hμ le_rfl hx.le
  rw [variance,variance,abs_of_pos hx,abs_zero]
  linarith [gamma_strict h.continuous (h.integrable hd hH h0 ht)
    h.nonneg (h.zero_pos hd hH h0 ht) hx]

end Kpz.Profile.Step

namespace Kpz.Profile

open Step

/-- The step retains its sign, and the variance has a strict minimum at zero,
without any regularity assumption on the limiting frequency law. -/
theorem exchange_step_sign {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
    (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) :
    ∃ (G : ℝ → ℝ) (μ : ProbabilityMeasure ℝ) (δ : ℝ),
      StrongLimit q G ∧ FrequencyLaw G μ ∧ Convergence q (profile μ) δ ∧
      0 < signConstant ∧ Function.Even (variance G) ∧
      (∀ x, |profile μ x| < 1/2) ∧
      ∀ x, 0 < x →
        HasDerivAt (variance G) (1-2*profile μ x) x ∧
        2*signConstant*x/(x+momentCoefficient G 1) ≤ 1-2*profile μ x ∧
        1-2*profile μ x ≤ 2-2*signConstant ∧
        signConstant*x^2/(x+momentCoefficient G 1) ≤ variance G x - variance G 0 ∧
        variance G x - variance G 0 < x := by
  obtain ⟨G,μ,δ,h,hμ,_,hδ,_⟩ := exchange_step hd hH h0 ht
  have hi : Integrable radius (μ : Measure ℝ) :=
    (h.frequency_moment hd hH h0 ht hμ (by norm_num : (0:ℝ)<2/3) (by norm_num)).1
  refine ⟨G,μ,δ,h,hμ,hδ,signConstant_pos,variance_even _,profile_strict μ hi,?_⟩
  intro x hx
  obtain ⟨hl,hu⟩ := retained_physical h hd hH h0 ht hμ hx
  exact ⟨variance_deriv h.continuous (h.even hd hH h0 ht) (h.integrable hd hH h0 ht)
    hμ hx,hl,hu,variance_minimum h hd hH h0 ht hμ hx⟩

end Kpz.Profile
