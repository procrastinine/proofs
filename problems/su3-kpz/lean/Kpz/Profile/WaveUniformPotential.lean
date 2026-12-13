import Kpz.Profile.WaveUniformCubic
import Kpz.Profile.WaveUniformMeasure
import Kpz.Profile.ScatterCdfSpatial
import Kpz.Profile.ScatterCdfMoments

/-!
# Current quotient and potential of a spatial density

The primitive of the response equals the mean distance to a random
point sampled from the spatial density. This identity fixes the scale
at the origin and gives a direct bound on the effect of a change of
scale at every other point.
-/

noncomputable section

open Real Set Filter MeasureTheory FourierTransform
open scoped Topology ENNReal

namespace Kpz.Profile.UniformColour

open Painleve

open Kpz.Setting Kpz.Transport

variable {f g : ℝ → ℝ} {r c : ℝ} {n : ℕ}

theorem Shape.quotient (h : Shape f) (hf : ∀ x, 0 ≤ f x) : Quotient f :=
  ⟨h.continuous.measurable, h.integrable, h.even, hf, by rw [h.mass]; norm_num⟩

theorem Shape.density_measure (h : Shape f) :
    Quotient.normalized f = volume.withDensity (fun x => ENNReal.ofReal (f x)) := by
  simp only [Quotient.normalized, h.mass, div_one]

theorem Shape.characteristic (h : Shape f) (hf : ∀ x, 0 ≤ f x) (p : ℝ) :
    charFun (Quotient.normalized f) p = (cosine f p : ℂ) := by
  rw [(h.quotient hf).normalized_characteristic, h.mass, div_one]

theorem Shape.cosine_strict (h : Shape f) (hf : ∀ x, 0 ≤ f x)
    (ht : ∀ᶠ x in atTop, 0 < f x) {p : ℝ} (hp : 0 < p) : cosine f p < 1 := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp ht
  obtain ⟨n, hn⟩ := exists_nat_gt ((M*p - π)/(2*π))
  let x := (π + (n:ℝ)*(2*π))/p
  have hx : M ≤ x := by
    rw [show x = _ from rfl, le_div_iff₀ hp]
    linarith only [(div_lt_iff₀ (by positivity : 0 < 2*π)).mp hn]
  have hx' : cos (p*x) = -1 := by
    unfold x
    rw [mul_div_cancel₀ _ hp.ne', cos_add_nat_mul_two_pi, cos_pi]
  let H := fun y => f y - cos (p*y) * f y
  have hc := h.continuous
  have h₁ : Continuous H := by unfold H; fun_prop
  have h₂ : 0 ≤ H := fun y => sub_nonneg.mpr
    (mul_le_of_le_one_left (hf y) (cos_le_one _))
  have h₃ : H x ≠ 0 := by
    unfold H
    rw [hx']
    linarith only [hM x hx]
  have h₄ := integral_pos_of_integrable_nonneg_ne_zero h₁
    (h.integrable.sub (cosine_integrable h.integrable p)) h₂ h₃
  unfold H at h₄
  rw [integral_sub h.integrable (cosine_integrable h.integrable p), h.mass] at h₄
  exact sub_pos.mp h₄

theorem Shape.curve (h : Shape f) (hf : ∀ x, 0 ≤ f x)
    (ht : Cubic f n r c) (hr : 0 < r) (hc : 0 < c) :
    Curve (cosine f) := by
  refine ⟨?_, (cosine_zero f).trans h.mass, fun _ hp => h.cosine_strict hf (ht.positive hc) hp⟩
  have he := cubic_char_analytic ht hr h.continuous h.even hf _ h.density_measure
  simpa only [h.characteristic hf, Complex.ofReal_re] using he

/-- The value at zero is immaterial in all integrals. -/
def current (f : ℝ → ℝ) (p : ℝ) := (1 - cosine f p) * (p^2)⁻¹

theorem Shape.response_current (h : Shape f) : response (current f) = cosine f := by
  funext p
  by_cases hp : p = 0
  · simp [hp, response, cosine_zero, h.mass]
  unfold response current
  field_simp
  ring

theorem Shape.cosine_bound (h : Shape f) (hf : ∀ x, 0 ≤ f x) (p : ℝ) :
    |cosine f p| ≤ 1 := by
  let ν : ProbabilityMeasure ℝ := ⟨Quotient.normalized f, (h.quotient hf).normalized_prob⟩
  have he := Frequency.char_bound ν p
  change |(charFun (Quotient.normalized f) p).re| ≤ 1 at he
  rwa [h.characteristic hf, Complex.ofReal_re] at he

theorem Shape.height_pos (h : Shape f) (hf : ∀ x, 0 ≤ f x)
    (ht : Cubic f n r c) (hr : 0 < r) (hc : 0 < c) : 0 < potential f 1 0 := by
  have hi := cubic_tilt ht hr h.continuous h.even hf
  have hcont := h.continuous
  have hint : Integrable (fun x => |x| * f x) := by
    refine ((hi 1).add (hi (-1))).mono' (by fun_prop) ?_
    filter_upwards with x
    have hu : exp |x| ≤ exp x + exp (-x) := by
      rcases le_total 0 x with hx'|hx'
      · rw [abs_of_nonneg hx']; exact le_add_of_nonneg_right (exp_pos _).le
      rw [abs_of_nonpos hx']; exact le_add_of_nonneg_left (exp_pos _).le
    have hx : |x| ≤ exp x + exp (-x) := by linarith only [hu, Real.add_one_le_exp |x|]
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hf _))]
    simp only [Pi.add_apply, one_mul, neg_one_mul]
    exact (mul_le_mul_of_nonneg_right hx (hf x)).trans_eq (by ring)
  rw [potential_origin _ zero_le_one, one_mul]
  obtain ⟨x,hx,hx'⟩ := ((eventually_gt_atTop (0:ℝ)).and (ht.positive hc)).exists
  exact integral_pos_of_integrable_nonneg_ne_zero (by fun_prop) hint
    (fun y => mul_nonneg (abs_nonneg _) (hf y)) (mul_pos (abs_pos.mpr hx.ne') hx').ne'

/-- A finite, positive first moment is sufficient to construct the
integrable quotient. No higher moments or density asymptotics are needed. -/
theorem Shape.current_of_height (h : Shape f) (hf : ∀ x, 0 ≤ f x)
    (hp : 0 < potential f 1 0) :
    Quotient (current f) := by
  have hm := (cosine_continuous h.integrable h.even).measurable
  have h₁ : Measurable (current f) := by unfold current; fun_prop
  have h₂ : ∀ p, 0 ≤ current f p := fun p => mul_nonneg
    (sub_nonneg.mpr (abs_le.mp (h.cosine_bound hf p)).2) (by positivity)
  have he : Function.Even (current f) := fun x => by
    rw [current, current, cosine_even, neg_sq]
  let H := fun (x t : ℝ) => f x * ((1-cos (t*x))*weight 1 t)
  let σ := volume.restrict (Ioi (0:ℝ))
  have hn (x t : ℝ) : 0 ≤ H x t := mul_nonneg (hf _) (mul_nonneg
    (sub_nonneg.mpr (cos_le_one _)) (weight_nonneg _ _))
  have hT (x : ℝ) : (∫ t, H x t ∂σ) = (|x| * f x)*momentNormalizer 1 := by
    unfold H σ
    rw [integral_const_mul, (fractionalKernel_dilate zero_lt_one (by norm_num) x).2,
      Real.rpow_one]
    ring
  have hX (t : ℝ) : (∫ x, H x t) = current f t := by
    have hd : (fun x => H x t) = fun x => (f x - cos (t*x)*f x)*weight 1 t := by
      funext x
      unfold H
      ring
    rw [hd, integral_mul_const,
      integral_sub h.integrable (cosine_integrable h.integrable t), h.mass]
    rw [weight, show (-1-1:ℝ) = -2 by norm_num, Real.rpow_neg (abs_nonneg _),
      Real.rpow_two, sq_abs]
    rfl
  have hcont := h.continuous
  have hint : Integrable (Function.uncurry H) (volume.prod σ) := by
    apply (integrable_prod_iff (by dsimp [H,Function.uncurry,weight]; fun_prop)).mpr
    refine ⟨.of_forall fun x => ?_, ((integrable_of_height hp).mul_const
      (momentNormalizer 1)).congr ?_⟩
    · exact (fractionalKernel_dilate zero_lt_one (by norm_num) x).1.const_mul (f x)
    exact .of_forall fun x => by
      simp only [Function.uncurry, Real.norm_of_nonneg (hn _ _), hT]
  have hpos : 0 < ∫ t, current f t := by
    rw [Nonlinear.half_integral he]
    change 0 < 2 * ∫ t, current f t ∂σ
    simp_rw [← hX]
    rw [← integral_integral_swap hint]
    simp_rw [hT]
    rw [integral_mul_const]
    rw [potential_origin _ zero_le_one, one_mul] at hp
    exact mul_pos (by norm_num) (mul_pos hp (momentNormalizer_pos zero_lt_one (by norm_num)))
  refine ⟨h₁,?_,he,h₂,hpos⟩
  by_contra hh
  exact hpos.ne' (integral_undef hh)

theorem Shape.variance_of_response (h : Shape f) (hf : ∀ x, 0 ≤ f x)
    (he : Function.Even g) (hi : Integrable g) {a : ℝ}
    (hr : ∀ p, response g p = cosine f (a*p)) (x : ℝ) :
    Step.variance g x = potential f a x := by
  let ν : ProbabilityMeasure ℝ := ⟨Quotient.normalized f, (h.quotient hf).normalized_prob⟩
  let ρ : ProbabilityMeasure ℝ := ν.map (a * ·)
  have hρ (t : ℝ) : charFun (ρ : Measure ℝ) t = (response g t : ℂ) := by
    change charFun ((Quotient.normalized f).map (a * ·)) t = _
    rw [charFun_map_mul, h.characteristic hf, hr]
  have hs (t : ℝ) : (charFun (Frequency.shifted ρ x) t).re = response g t * cos (t*x) := by
    rw [Frequency.shifted_characteristic _ _ _ (by rw [hρ, Complex.ofReal_im]),
      hρ, Complex.ofReal_re]
  obtain ⟨hint, hv⟩ := Step.primitive_variance he hi x
  unfold Cosine.integrand at hint
  simp only [← hs] at hint
  have hm := (Frequency.cosine_moment zero_lt_one (by norm_num) hint).2
  simp only [hs] at hm
  rw [hv, Cosine.primitive]
  unfold Cosine.integrand
  rw [hm,
    mul_div_cancel_left₀ _ (momentNormalizer_pos zero_lt_one (by norm_num)).ne',
    Frequency.shifted_moment, Frequency.translatedMoment]
  simp only [Real.rpow_one]
  change (∫ y, |y-x| ∂(Quotient.normalized f).map (a * ·)) = _
  rw [integral_map (by fun_prop) (by fun_prop), h.density_measure,
    integral_withDensity_eq_integral_toReal_smul h.continuous.measurable.ennreal_ofReal
      (by simp)]
  exact integral_congr_ae (.of_forall fun y => by
    dsimp only
    rw [ENNReal.toReal_ofReal (hf _), smul_eq_mul, mul_comm])

theorem Shape.potential_current (h : Shape f) (hf : ∀ x, 0 ≤ f x)
    (hp : 0 < potential f 1 0) :
    Step.variance (current f) = potential f 1 := by
  have hg := h.current_of_height hf hp
  exact funext (h.variance_of_response hf hg.even hg.integrable
    (a := 1) fun p => by rw [h.response_current, one_mul])

end Kpz.Profile.UniformColour
