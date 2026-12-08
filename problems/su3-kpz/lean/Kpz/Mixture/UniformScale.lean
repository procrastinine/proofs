import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Scale mixtures of the uniform law

Let `U` be uniform on `[-1, 1]` (`unifOne`) and `A` an independent real random variable with law
`ρ`.  The law of `A U` is `scaleMix ρ`; in the notation of cor:mixture-limits it
is the law of `U_A`, the uniform variable on `[-A, A]` with a random half-width.  Its
characteristic function is `θ ↦ E sinc(θ A)` (`charFun_scaleMix`).

* `exists_mixing_of_tendsto`: if `E sinc(θ A_n) → f(θ)` for every `θ` and `f` is continuous at `0`,
  then `f(θ) = E sinc(θ A)` for a random variable `A`; closed sets carrying all `A_n` carry `A`.
  This is the compactness step in the proof of cor:mixture-limits: tightness of
  the half-widths, a convergent subsequence, and convergence of the characteristic functions.
* `scaleMix_neg`, `scaleMix_cdf_convexOn`, `scaleMix_cdf_concaveOn`: for `A ≥ 0` the law of `U_A`
  is symmetric and unimodal about `0`: its distribution function is convex on `(-∞, 0)` and concave
  on `(0, ∞)` (cor:mixture-limits and its proof).
* `scaleMix_kurtosis`: `E Y⁴ ≥ (9/5) (E Y²)²` for `Y = U_A`, as an inequality in `[0, ∞]`
  (cor:mixture-limits and its proof); `scaleMix_kurtosis_real` is the same for Bochner integrals when
  `E Y⁴ < ∞`.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace Kpz.Mixture

/-- The uniform law on `[-1, 1]`. -/
def unifOne : Measure ℝ := ENNReal.ofReal (1 / 2) • volume.restrict (Icc (-1) 1)

instance : IsProbabilityMeasure unifOne := by
  refine ⟨?_⟩
  rw [unifOne, smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Icc, smul_eq_mul, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- The law of `A U`, with `A` of law `ρ` and `U` uniform on `[-1, 1]` independent of `A`. -/
def scaleMix (ρ : Measure ℝ) : Measure ℝ := (ρ.prod unifOne).map fun p => p.1 * p.2

instance (ρ : Measure ℝ) [IsProbabilityMeasure ρ] : IsProbabilityMeasure (scaleMix ρ) :=
  inferInstanceAs (IsProbabilityMeasure ((ρ.prod unifOne).map fun p => p.1 * p.2))

/-! ### Characteristic functions -/

/-- The characteristic function of the uniform law on `[-1, 1]` is `sinc`. -/
lemma charFun_unifOne (t : ℝ) : charFun unifOne t = (Real.sinc t : ℂ) := by
  rw [charFun_apply_real, unifOne, integral_smul_measure, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num)]
  by_cases ht : t = 0
  · subst ht
    simp [Real.sinc_zero]
    norm_num
  · have hc : (t : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.2 ht) Complex.I_ne_zero
    have e : ∀ x : ℝ, Complex.exp (t * x * Complex.I) = Complex.exp ((t * Complex.I) * x) := by
      intro x; ring_nf
    simp_rw [e]
    rw [integral_exp_mul_complex hc, Real.sinc_of_ne_zero ht]
    have e1 : Complex.exp ((t : ℂ) * Complex.I * ((1 : ℝ) : ℂ)) =
        Complex.cos t + Complex.sin t * Complex.I := by
      rw [Complex.ofReal_one, mul_one, Complex.exp_mul_I]
    have e2 : Complex.exp ((t : ℂ) * Complex.I * ((-1 : ℝ) : ℂ)) =
        Complex.cos t - Complex.sin t * Complex.I := by
      have : (t : ℂ) * Complex.I * ((-1 : ℝ) : ℂ) = (-(t : ℂ)) * Complex.I := by push_cast; ring
      rw [this, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      ring
    rw [e1, e2, ENNReal.toReal_ofReal (by norm_num)]
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht
    push_cast
    rw [Complex.real_smul]
    field_simp
    push_cast
    ring

lemma charFun_scaleMix (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (θ : ℝ) :
    charFun (scaleMix ρ) θ = ((∫ a, Real.sinc (θ * a) ∂ρ : ℝ) : ℂ) := by
  rw [charFun_apply_real, scaleMix, integral_map (by fun_prop) (by fun_prop), integral_prod,
    ← integral_complex_ofReal]
  · refine integral_congr_ae (.of_forall fun a => ?_)
    have h := charFun_unifOne (θ * a)
    rw [charFun_apply_real] at h
    simp only [← h]
    refine integral_congr_ae (.of_forall fun u => ?_)
    simp only
    push_cast
    ring_nf
  · refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (.of_forall fun p => ?_)
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

/-- `a ↦ sinc(θ a)` as a bounded continuous function. -/
def sincB (θ : ℝ) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun a => Real.sinc (θ * a))
    (Real.continuous_sinc.comp (continuous_const.mul continuous_id)) 1
    fun _ => Real.abs_sinc_le_one _

/-! ### Tightness of the half-widths -/

lemma unifOne_Ioc : unifOne (Ioc (1 / 2) 1) = ENNReal.ofReal (1 / 4) := by
  have hsub : Ioc (1 / 2 : ℝ) 1 ⊆ Icc (-1) 1 := fun u hu => ⟨by linarith [hu.1], hu.2⟩
  rw [unifOne, smul_apply, Measure.restrict_apply measurableSet_Ioc,
    inter_eq_left.2 hsub, Real.volume_Ioc, smul_eq_mul, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- `P(|A| > 2r) ≤ 4 P(|A U| > r)`. -/
lemma tail_le_scaleMix (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (r : ℝ) :
    ρ {a | 2 * r < ‖a‖} ≤ 4 * scaleMix ρ {x | r < ‖x‖} := by
  have hm : MeasurableSet {x : ℝ | r < ‖x‖} := measurableSet_lt measurable_const measurable_norm
  rw [scaleMix, Measure.map_apply (by fun_prop) hm]
  have hsub : {a : ℝ | 2 * r < ‖a‖} ×ˢ Ioc (1 / 2 : ℝ) 1 ⊆
      (fun p : ℝ × ℝ => p.1 * p.2) ⁻¹' {x | r < ‖x‖} := by
    rintro ⟨a, u⟩ ⟨ha, hu⟩
    simp only [mem_ofPred_eq, mem_preimage, Real.norm_eq_abs, abs_mul] at ha ⊢
    rw [abs_of_pos (by linarith [hu.1] : 0 < u)]
    nlinarith [mul_nonneg (abs_nonneg a) (sub_nonneg.2 hu.1.le)]
  calc ρ {a | 2 * r < ‖a‖}
      = 4 * (ρ {a | 2 * r < ‖a‖} * unifOne (Ioc (1 / 2) 1)) := by
        rw [unifOne_Ioc, mul_comm (ρ _), ← mul_assoc,
          show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
        norm_num
    _ = 4 * (ρ.prod unifOne) ({a : ℝ | 2 * r < ‖a‖} ×ˢ Ioc (1 / 2 : ℝ) 1) := by
        rw [Measure.prod_prod]
    _ ≤ _ := by gcongr

lemma tight_of_scaleMix_tight {ρ : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (ρ n)]
    (h : IsTightMeasureSet (range fun n => scaleMix (ρ n))) : IsTightMeasureSet (range ρ) := by
  rw [isTightMeasureSet_iff_tendsto_measure_norm_gt] at h ⊢
  have h2 : Tendsto (fun r : ℝ =>
      4 * ⨆ μ ∈ range (fun n => scaleMix (ρ n)), μ {x | r / 2 < ‖x‖}) atTop (𝓝 0) := by
    have h3 := ENNReal.Tendsto.const_mul
      (h.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)))
      (Or.inr (by norm_num : (4 : ℝ≥0∞) ≠ ⊤))
    simpa using h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => bot_le)
    fun r => ?_
  refine iSup₂_le ?_
  rintro μ ⟨n, rfl⟩
  have h4 := tail_le_scaleMix (ρ n) (r / 2)
  rw [show 2 * (r / 2) = r by ring] at h4
  refine h4.trans ?_
  gcongr
  exact le_iSup₂_of_le (scaleMix (ρ n)) ⟨n, rfl⟩ le_rfl

/-! ### Limits of scale mixtures -/

/-- If `E sinc(θ A_n) → f(θ)` for all `θ` and `f` is continuous at `0`, then `f(θ) = E sinc(θ A)`
for some `A`; a closed set carrying every `A_n` carries `A`. -/
theorem exists_mixing_of_tendsto {ρ : ℕ → ProbabilityMeasure ℝ} {f : ℝ → ℂ}
    (hf : ContinuousAt f 0)
    (h : ∀ θ, Tendsto (fun n => ((∫ a, Real.sinc (θ * a) ∂(ρ n : Measure ℝ) : ℝ) : ℂ)) atTop
      (𝓝 (f θ))) :
    ∃ ρ₀ : ProbabilityMeasure ℝ,
      (∀ θ, f θ = ((∫ a, Real.sinc (θ * a) ∂(ρ₀ : Measure ℝ) : ℝ) : ℂ)) ∧
      ∀ F : Set ℝ, IsClosed F → (∀ n, (ρ n : Measure ℝ) F = 1) → (ρ₀ : Measure ℝ) F = 1 := by
  have ht1 : IsTightMeasureSet (range fun n => scaleMix (ρ n : Measure ℝ)) :=
    isTightMeasureSet_of_tendsto_charFun hf fun θ => by
      simpa only [charFun_scaleMix] using h θ
  have ht2 : IsTightMeasureSet (range fun n => (ρ n : Measure ℝ)) := tight_of_scaleMix_tight ht1
  have hc : IsCompact (closure (range ρ)) := by
    refine isCompact_closure_of_isTightMeasureSet ?_
    convert ht2 using 1
    ext μ
    simp
  obtain ⟨ρ₀, -, φ, hφ, hlim⟩ := hc.tendsto_subseq fun n => subset_closure (mem_range_self n)
  refine ⟨ρ₀, fun θ => ?_, fun F hF h1 => ?_⟩
  · refine tendsto_nhds_unique ((h θ).comp hφ.tendsto_atTop) ?_
    have h5 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim) (sincB θ)
    exact (Complex.continuous_ofReal.tendsto _).comp h5
  · have h6 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim hF
    simp only [Function.comp_apply, h1, limsup_const] at h6
    exact le_antisymm prob_le_one h6

/-- A law whose characteristic function is a limit of characteristic functions of scale mixtures
of the uniform law is such a mixture. -/
theorem scaleMix_of_tendsto {ρ : ℕ → ProbabilityMeasure ℝ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν]
    (h : ∀ θ, Tendsto (fun n => ((∫ a, Real.sinc (θ * a) ∂(ρ n : Measure ℝ) : ℝ) : ℂ)) atTop
      (𝓝 (charFun ν θ))) :
    ∃ ρ₀ : ProbabilityMeasure ℝ, ν = scaleMix (ρ₀ : Measure ℝ) ∧
      ∀ F : Set ℝ, IsClosed F → (∀ n, (ρ n : Measure ℝ) F = 1) → (ρ₀ : Measure ℝ) F = 1 := by
  obtain ⟨ρ₀, h1, h2⟩ := exists_mixing_of_tendsto continuous_charFun.continuousAt h
  refine ⟨ρ₀, Measure.ext_of_charFun (funext fun θ => ?_), h2⟩
  rw [h1 θ, charFun_scaleMix]

/-! ### Symmetry -/

theorem scaleMix_neg (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    (scaleMix ρ).map Neg.neg = scaleMix ρ := by
  apply Measure.ext_of_charFun
  funext u
  have E : (Neg.neg : ℝ → ℝ) = ((-1 : ℝ) * ·) := by funext x; simp
  rw [E, charFun_map_mul, charFun_scaleMix, charFun_scaleMix]
  simp only [neg_mul, one_mul, Real.sinc_neg]

/-! ### The distribution function -/

/-- `P(a U ≤ z)` for `U` uniform on `[-1, 1]`. -/
def unifCdf (a z : ℝ) : ℝ := unifOne.real {u | a * u ≤ z}

lemma unifOne_Iic (v : ℝ) : unifOne.real (Iic v) = max 0 (min 1 v + 1) / 2 := by
  have e : Iic v ∩ Icc (-1) 1 = Icc (-1) (min 1 v) := by
    ext u
    simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]
    tauto
  rw [Measure.real, unifOne, smul_apply, Measure.restrict_apply measurableSet_Iic,
    e, Real.volume_Icc, smul_eq_mul, ← ENNReal.ofReal_mul (by norm_num),
    ENNReal.toReal_ofReal']
  rcases le_total 0 (min 1 v + 1) with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]
    ring
  · rw [max_eq_left h, max_eq_right (by linarith)]
    ring

lemma unifCdf_pos {a : ℝ} (ha : 0 < a) (z : ℝ) :
    unifCdf a z = max 0 (min 1 (z / a) + 1) / 2 := by
  have e : {u : ℝ | a * u ≤ z} = Iic (z / a) := by
    ext u
    simp only [mem_ofPred_eq, mem_Iic, le_div_iff₀' ha]
  rw [unifCdf, e, unifOne_Iic]

lemma unifCdf_zero_neg {z : ℝ} (hz : z < 0) : unifCdf 0 z = 0 := by
  have e : {u : ℝ | 0 * u ≤ z} = ∅ := by
    ext u
    simp [not_le.2 hz]
  rw [unifCdf, e, measureReal_empty]

lemma unifCdf_zero_nonneg {z : ℝ} (hz : 0 ≤ z) : unifCdf 0 z = 1 := by
  have e : {u : ℝ | 0 * u ≤ z} = univ := by
    ext u
    simp [hz]
  rw [unifCdf, e, probReal_univ]

lemma measurableSet_mul_le (z : ℝ) : MeasurableSet {p : ℝ × ℝ | p.1 * p.2 ≤ z} :=
  measurableSet_le (by fun_prop) measurable_const

lemma measurable_unifCdf (z : ℝ) : Measurable fun a => unifCdf a z :=
  (measurable_measure_prodMk_left (measurableSet_mul_le z)).ennreal_toReal

lemma integrable_unifCdf (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (z : ℝ) :
    Integrable (fun a => unifCdf a z) ρ := by
  refine (integrable_const (1 : ℝ)).mono' (measurable_unifCdf z).aestronglyMeasurable
    (.of_forall fun a => ?_)
  rw [Real.norm_eq_abs, unifCdf, abs_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

/-- `P(A U ≤ z) = E P(a U ≤ z)|_{a = A}`. -/
lemma scaleMix_Iic (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (z : ℝ) :
    (scaleMix ρ).real (Iic z) = ∫ a, unifCdf a z ∂ρ := by
  have hS := measurableSet_mul_le z
  rw [Measure.real, scaleMix, Measure.map_apply (by fun_prop) measurableSet_Iic]
  change ((ρ.prod unifOne) {p : ℝ × ℝ | p.1 * p.2 ≤ z}).toReal = _
  rw [Measure.prod_apply hS]
  exact (integral_toReal (measurable_measure_prodMk_left hS).aemeasurable
    (.of_forall fun a => measure_lt_top _ _)).symm

/-- For `A ≥ 0` the distribution function of `A U` is convex on `(-∞, 0)` (cor:mixture-limits). -/
theorem scaleMix_cdf_convexOn (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hρ : ρ (Iio 0) = 0) :
    ConvexOn ℝ (Iio 0) fun z => (scaleMix ρ).real (Iic z) := by
  refine ⟨convex_Iio 0, fun x hx y hy s t hs ht hst => ?_⟩
  simp only [scaleMix_Iic, smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_unifCdf ρ x).const_mul s) ((integrable_unifCdf ρ y).const_mul t)]
  refine integral_mono_ae (integrable_unifCdf ρ _)
    (((integrable_unifCdf ρ x).const_mul s).add ((integrable_unifCdf ρ y).const_mul t)) ?_
  have hpos : ∀ᵐ a ∂ρ, 0 ≤ a := by
    rw [ae_iff]
    simp only [not_le]
    exact hρ
  have hx' : x < 0 := hx
  have hy' : y < 0 := hy
  have hz : s * x + t * y < 0 := by
    have := (convex_Iio (0 : ℝ)) hx hy hs ht hst
    simpa using this
  filter_upwards [hpos] with a ha
  rcases ha.eq_or_lt with rfl | ha
  · rw [unifCdf_zero_neg hz, unifCdf_zero_neg hx', unifCdf_zero_neg hy']
    simp
  · have e : ∀ {w : ℝ}, w < 0 → min 1 (w / a) = w / a := fun hw =>
      min_eq_right (by have := div_neg_of_neg_of_pos hw ha; linarith)
    rw [unifCdf_pos ha, unifCdf_pos ha, unifCdf_pos ha, e hz, e hx', e hy']
    have h1 := le_max_left 0 (x / a + 1)
    have h2 := le_max_right 0 (x / a + 1)
    have h3 := le_max_left 0 (y / a + 1)
    have h4 := le_max_right 0 (y / a + 1)
    have h5 : max 0 ((s * x + t * y) / a + 1) ≤
        s * max 0 (x / a + 1) + t * max 0 (y / a + 1) := by
      refine max_le (add_nonneg (mul_nonneg hs h1) (mul_nonneg ht h3)) ?_
      have e2 : (s * x + t * y) / a + 1 = s * (x / a + 1) + t * (y / a + 1) := by
        have e3 : s * (x / a + 1) + t * (y / a + 1) = (s * x + t * y) / a + (s + t) := by ring
        rw [e3, hst]
      rw [e2]
      exact add_le_add (mul_le_mul_of_nonneg_left h2 hs) (mul_le_mul_of_nonneg_left h4 ht)
    linarith

/-- For `A ≥ 0` the distribution function of `A U` is concave on `(0, ∞)` (cor:mixture-limits). -/
theorem scaleMix_cdf_concaveOn (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hρ : ρ (Iio 0) = 0) :
    ConcaveOn ℝ (Ioi 0) fun z => (scaleMix ρ).real (Iic z) := by
  refine ⟨convex_Ioi 0, fun x hx y hy s t hs ht hst => ?_⟩
  simp only [scaleMix_Iic, smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_unifCdf ρ x).const_mul s) ((integrable_unifCdf ρ y).const_mul t)]
  refine integral_mono_ae
    (((integrable_unifCdf ρ x).const_mul s).add ((integrable_unifCdf ρ y).const_mul t))
    (integrable_unifCdf ρ _) ?_
  have hpos : ∀ᵐ a ∂ρ, 0 ≤ a := by
    rw [ae_iff]
    simp only [not_le]
    exact hρ
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  have hz : 0 < s * x + t * y := by
    have := (convex_Ioi (0 : ℝ)) hx hy hs ht hst
    simpa using this
  filter_upwards [hpos] with a ha
  rcases ha.eq_or_lt with rfl | ha
  · rw [unifCdf_zero_nonneg hz.le, unifCdf_zero_nonneg hx'.le, unifCdf_zero_nonneg hy'.le]
    simp [hst]
  · have e : ∀ {w : ℝ}, 0 < w → max 0 (min 1 (w / a) + 1) = min 1 (w / a) + 1 := fun hw =>
      max_eq_right (by have := le_min zero_le_one (div_pos hw ha).le; linarith)
    rw [unifCdf_pos ha, unifCdf_pos ha, unifCdf_pos ha, e hz, e hx', e hy']
    have h1 := min_le_left 1 (x / a)
    have h2 := min_le_right 1 (x / a)
    have h3 := min_le_left 1 (y / a)
    have h4 := min_le_right 1 (y / a)
    have h5 : s * min 1 (x / a) + t * min 1 (y / a) ≤ min 1 ((s * x + t * y) / a) := by
      refine le_min ?_ ?_
      · calc s * min 1 (x / a) + t * min 1 (y / a) ≤ s * 1 + t * 1 :=
              add_le_add (mul_le_mul_of_nonneg_left h1 hs) (mul_le_mul_of_nonneg_left h3 ht)
          _ = 1 := by rw [mul_one, mul_one, hst]
      · have e2 : (s * x + t * y) / a = s * (x / a) + t * (y / a) := by ring
        rw [e2]
        exact add_le_add (mul_le_mul_of_nonneg_left h2 hs) (mul_le_mul_of_nonneg_left h4 ht)
    have e3 : s * ((min 1 (x / a) + 1) / 2) + t * ((min 1 (y / a) + 1) / 2) =
        (s * min 1 (x / a) + t * min 1 (y / a) + (s + t)) / 2 := by ring
    rw [e3, hst]
    linarith

/-! ### Moments and the kurtosis bound -/

lemma lintegral_unifOne_pow {n : ℕ} (hn : Even n) :
    ∫⁻ u, ENNReal.ofReal (u ^ n) ∂unifOne = ENNReal.ofReal (1 / (n + 1)) := by
  have hI : ∫ u in Icc (-1 : ℝ) 1, u ^ n = 2 / (n + 1) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
      integral_pow, one_pow, Odd.neg_one_pow hn.add_one]
    ring
  rw [unifOne, lintegral_smul_measure,
    ← ofReal_integral_eq_lintegral_ofReal ((continuous_pow n).integrableOn_Icc)
      (.of_forall fun u => hn.pow_nonneg u), hI, smul_eq_mul,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

lemma lintegral_scaleMix_pow (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {n : ℕ} (hn : Even n) :
    ∫⁻ y, ENNReal.ofReal (y ^ n) ∂scaleMix ρ =
      (∫⁻ a, ENNReal.ofReal (a ^ n) ∂ρ) * ENNReal.ofReal (1 / (n + 1)) := by
  rw [scaleMix, lintegral_map (by fun_prop) (by fun_prop), lintegral_prod _ (by fun_prop)]
  rw [← lintegral_mul_const _ (by fun_prop)]
  refine lintegral_congr fun a => ?_
  rw [← lintegral_unifOne_pow hn, ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun u => ?_
  rw [mul_pow, ENNReal.ofReal_mul (hn.pow_nonneg a)]

/-- `(E A²)² ≤ E A⁴`. -/
lemma sq_lintegral_sq_le (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    (∫⁻ a, ENNReal.ofReal (a ^ 2) ∂ρ) ^ 2 ≤ ∫⁻ a, ENNReal.ofReal (a ^ 4) ∂ρ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ρ Real.HolderConjugate.two_two
    (f := fun a => ENNReal.ofReal (a ^ 2)) (g := fun _ => 1) (by fun_prop) (by fun_prop)
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] at h
  have e : ∀ a : ℝ, ENNReal.ofReal (a ^ 2) ^ (2 : ℝ) = ENNReal.ofReal (a ^ 4) := by
    intro a
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ← ENNReal.ofReal_pow
      (sq_nonneg a)]
    congr 1
    ring
  simp only [e] at h
  calc (∫⁻ a, ENNReal.ofReal (a ^ 2) ∂ρ) ^ 2
      ≤ ((∫⁻ a, ENNReal.ofReal (a ^ 4) ∂ρ) ^ (1 / (2 : ℝ))) ^ 2 := by gcongr
    _ = ∫⁻ a, ENNReal.ofReal (a ^ 4) ∂ρ := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num

/-- **Kurtosis bound** (cor:mixture-limits and its proof): `E Y⁴ ≥ (9/5) (E Y²)²` for `Y = A U`, in `[0, ∞]`. -/
theorem scaleMix_kurtosis (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    ENNReal.ofReal (9 / 5) * (∫⁻ y, ENNReal.ofReal (y ^ 2) ∂scaleMix ρ) ^ 2 ≤
      ∫⁻ y, ENNReal.ofReal (y ^ 4) ∂scaleMix ρ := by
  have c3 : ENNReal.ofReal (9 / 5) * ENNReal.ofReal (1 / (((2 : ℕ) : ℝ) + 1)) ^ 2 =
      ENNReal.ofReal (1 / (((4 : ℕ) : ℝ) + 1)) := by
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [lintegral_scaleMix_pow ρ (by decide : Even 2), lintegral_scaleMix_pow ρ (by decide : Even 4),
    mul_pow, mul_left_comm, c3]
  gcongr
  exact sq_lintegral_sq_le ρ

/-- The kurtosis bound for Bochner integrals, when `E Y⁴ < ∞`. -/
theorem scaleMix_kurtosis_real (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (h4 : Integrable (fun y : ℝ => y ^ 4) (scaleMix ρ)) :
    9 / 5 * (∫ y, y ^ 2 ∂scaleMix ρ) ^ 2 ≤ ∫ y, y ^ 4 ∂scaleMix ρ := by
  have h2 : Integrable (fun y : ℝ => y ^ 2) (scaleMix ρ) := by
    refine ((integrable_const (1 : ℝ)).add h4).mono' (by fun_prop) (.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg y)]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (y ^ 2 - 1), sq_nonneg y]
  have h := scaleMix_kurtosis ρ
  rw [← ofReal_integral_eq_lintegral_ofReal h2 (.of_forall fun y => sq_nonneg y),
    ← ofReal_integral_eq_lintegral_ofReal h4 (.of_forall fun y => (by decide : Even 4).pow_nonneg y),
    ← ENNReal.ofReal_pow (integral_nonneg fun y => sq_nonneg y),
    ← ENNReal.ofReal_mul (by norm_num)] at h
  exact (ENNReal.ofReal_le_ofReal_iff
    (integral_nonneg fun y => (by decide : Even 4).pow_nonneg y)).1 h

end Kpz.Mixture
