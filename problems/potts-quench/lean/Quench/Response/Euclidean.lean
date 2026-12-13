module

public import Quench.Response.Rotation

/-!
# Imaginary time and complex boosts

The integral that defines a correlation at complex space and time is absolutely
convergent when both null arguments lie in the open right half-plane. Analytic
continuation of boost invariance then determines all spacelike rays, including
the limit of zero imaginary time at a nonzero spatial separation.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory Topology Complex
open scoped NNReal ENNReal

namespace Quench

def complexHeat (s t : ℂ) (p : Cone) : ℂ :=
  exp (-s * ↑(p.1 : ℝ)) * exp (-t * ↑(p.2 : ℝ))

def transform (μ : Measure Cone) (s t : ℂ) : ℂ := ∫ p, complexHeat s t p ∂μ

/-- Complex space and time in the frame moving with the drift. The Fourier sign
convention is exp(i p X - i h T), where p = a - b and h = a + b. -/
def correlation (μ : Measure Cone) (X T : ℂ) : ℂ :=
  transform μ ((T - X) * I) ((T + X) * I)

variable {μ ν : Measure Cone}

theorem complexHeat_measurable (s t : ℂ) : Measurable (complexHeat s t) := by
  unfold complexHeat
  fun_prop

theorem norm_complexHeat (s t : ℂ) (p : Cone) : ‖complexHeat s t p‖ = heat s.re t.re p := by
  simp only [complexHeat, norm_mul, norm_exp, mul_re, neg_re, ofReal_re, ofReal_im, mul_zero,
    sub_zero, heat]

theorem complexHeat_integrable (hμ : Integrable weight μ) {s t : ℂ}
    (hs : 0 < s.re) (ht : 0 < t.re) : Integrable (complexHeat s t) μ :=
  (heat_integrable hμ hs ht).mono' (complexHeat_measurable s t).aestronglyMeasurable
    (ae_of_all _ fun p => (norm_complexHeat s t p).le)

theorem transform_real (μ : Measure Cone) (s t : ℝ) :
    transform μ s t = laplace μ s t := by
  simp only [transform, complexHeat, laplace, ← integral_complex_ofReal, heat, ofReal_mul,
    ofReal_neg, ofReal_exp]

theorem transform_analytic (hμ : Integrable weight μ) {s t : ℂ → ℂ} {z : ℂ}
    (hs : AnalyticAt ℂ s z) (ht : AnalyticAt ℂ t z)
    (hp : 0 < (s z).re) (hq : 0 < (t z).re) :
    AnalyticAt ℂ (fun w => transform μ (s w) (t w)) z := by
  refine analytic_integral (F := fun w => complexHeat (s w) (t w))
    (fun w => (complexHeat_measurable _ _).aestronglyMeasurable)
    (heat_integrable hμ (half_pos hp) (half_pos hq)) ?_
  have h₁ : ∀ᶠ w in 𝓝 z, (s z).re / 2 < (s w).re :=
    ((continuous_re.tendsto _).comp hs.continuousAt.tendsto).eventually
      (lt_mem_nhds (half_lt_self hp))
  have h₂ : ∀ᶠ w in 𝓝 z, (t z).re / 2 < (t w).re :=
    ((continuous_re.tendsto _).comp ht.continuousAt.tendsto).eventually
      (lt_mem_nhds (half_lt_self hq))
  filter_upwards [h₁, h₂, hs.eventually_analyticAt, ht.eventually_analyticAt]
    with w hw hw' hds hdt
  intro p
  constructor
  · have ds := hds.differentiableAt
    have dt := hdt.differentiableAt
    unfold complexHeat
    fun_prop
  · rw [norm_complexHeat]
    unfold heat
    gcongr

/-- Along the complex hyperbola st = r² the integral is constant. -/
theorem Front.transform_eq (hf : Front μ) (hμ : Integrable weight μ)
    {s t : ℂ} {r : ℝ} (hr : 0 < r) (hs : 0 < s.re) (h : s * t = (r : ℂ) ^ 2) :
    transform μ s t = laplace μ r r := by
  have he : ∀ z : ℂ, 0 < z.re → transform μ z ((r : ℂ) ^ 2 / z) = laplace μ r r := by
    apply analytic_eq_right (F := fun z => transform μ z ((r : ℂ) ^ 2 / z))
      (G := fun _ => (laplace μ r r : ℂ)) _ (fun _ _ => analyticAt_const)
    · intro u hu
      rw [← ofReal_pow, ← ofReal_div, transform_real, ofReal_inj]
      apply hf.laplace_eq hμ hu hr
      field_simp
    · intro z hz
      have hn : z ≠ 0 := by rintro rfl; simp at hz
      apply transform_analytic hμ (s := id) (t := fun w => (r : ℂ) ^ 2 / w) analyticAt_id
        (analyticAt_const.fun_div analyticAt_id hn) hz
      rw [← ofReal_pow, div_re, ofReal_re, ofReal_im, zero_mul, zero_div, add_zero]
      exact div_pos (mul_pos (sq_pos_of_pos hr) hz) (normSq_pos.mpr hn)
  have hn : s ≠ 0 := by rintro rfl; simp at hs
  simpa only [← h, mul_div_cancel_left₀ _ hn] using he s hs

theorem Front.euclidean (hf : Front μ) (hμ : Integrable weight μ) (X : ℝ)
    {τ : ℝ} (hτ : 0 < τ) :
    correlation μ X (-(τ : ℂ) * I) =
      laplace μ (Real.sqrt (X ^ 2 + τ ^ 2)) (Real.sqrt (X ^ 2 + τ ^ 2)) := by
  have hp : 0 < X ^ 2 + τ ^ 2 := by positivity
  apply hf.transform_eq hμ (Real.sqrt_pos_of_pos hp)
  · simpa [mul_I_re] using hτ
  · rw [← ofReal_pow, Real.sq_sqrt hp.le, ofReal_add, ofReal_pow, ofReal_pow]
    ring_nf
    simp [I_sq]

theorem Front.angle (hf : Front μ) (hμ : Integrable weight μ) {r : ℝ} (hr : 0 < r)
    {z : ℂ} (hz : z.im ∈ Ioo (-Real.pi) 0) :
    correlation μ (r * cosh z) (r * sinh z) = laplace μ r r := by
  unfold correlation
  rw [← mul_sub, ← mul_add, add_comm (sinh z), cosh_add_sinh,
    show sinh z - cosh z = -exp (-z) by rw [← cosh_sub_sinh, neg_sub]]
  apply hf.transform_eq hμ hr
  · rw [mul_I_re, im_ofReal_mul, neg_im, exp_im, neg_im, Real.sin_neg]
    have h := Real.sin_neg_of_neg_of_neg_pi_lt hz.2 hz.1
    have he := Real.exp_pos (-z).re
    rw [mul_neg, neg_neg]
    exact mul_pos hr (mul_pos he (neg_pos.mpr h))
  · rw [exp_neg]
    have h := exp_ne_zero z
    field_simp
    ring_nf
    simp [I_sq]

/-- A boundary value at equal time needs only a nonzero spatial separation. -/
theorem Front.equal_time (hf : Front μ) (hμ : Integrable weight μ) {X : ℝ} (hX : X ≠ 0) :
    Tendsto (fun τ : ℝ => correlation μ X (-(τ : ℂ) * I)) (𝓝[>] 0)
      (𝓝 (laplace μ |X| |X| : ℂ)) := by
  let r := fun τ : ℝ => Real.sqrt (X ^ 2 + τ ^ 2)
  have hc : Continuous (fun τ : ℝ => (r τ : ℂ)) := by unfold r; fun_prop
  have h0 : r 0 = |X| := by simp [r, Real.sqrt_sq_eq_abs]
  have hp : 0 < (↑|X| : ℂ).re := abs_pos.mpr hX
  have ha := transform_analytic hμ (s := id) (t := id) analyticAt_id analyticAt_id hp hp
  have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rw [h0] at h
  rw [← transform_real]
  refine (ha.continuousAt.tendsto.comp h).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  exact (transform_real _ _ _).trans (hf.euclidean hμ X hτ).symm

/-- Spatial measurements on a positive progression determine the whole spectrum,
including its values at nonzero time, up to the measured amplitude. -/
theorem spatial_calibration (hμ : Integrable weight μ) (hν : Integrable weight ν)
    (hf : Spacelike μ) (hg : Spacelike ν) {a d A : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hA : 0 ≤ A)
    (hm : ∀ k : ℕ, let X := a + k * d
      Tendsto (fun τ : ℝ => correlation μ X (-(τ : ℂ) * I) -
        A * correlation ν X (-(τ : ℂ) * I)) (𝓝[>] 0) (𝓝 0)) :
    μ = ENNReal.ofReal A • ν := by
  have f := hf.front hμ
  have g := hg.front hν
  apply calibrated_spectrum hμ hν f g one_pos one_pos ha hd hA
  intro k
  have hp : 0 < a + k * d := by positivity
  have h := tendsto_nhds_unique ((f.equal_time hμ hp.ne').sub
    ((g.equal_time hν hp.ne').const_mul (A : ℂ))) (hm k)
  rw [abs_of_pos hp, sub_eq_zero, ← ofReal_mul, ofReal_inj] at h
  rwa [f.autocorrelation_eq hμ one_pos, g.autocorrelation_eq hν one_pos]

end Quench
end
