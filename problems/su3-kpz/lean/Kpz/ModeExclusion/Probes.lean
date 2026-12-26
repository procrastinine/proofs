import Kpz.ModeExclusion.ZeroFree
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Basic

/-!
# Independent modes seen by many probes

Consider two random vectors `X, Y` in a finite-dimensional real space `E` and a family `ℓ` of linear
probes. Suppose that the pair of readings `(ℓ i X, ℓ i Y)` has the same law for every `i`, with
Gaussian marginals. If `(X, Y)` has an independent summand `(a U, a V)` with a fixed vector `a ≠ 0`,
and the values `ℓ i a` fill an interval, then `(U, V)` is jointly Gaussian (`factor_gaussian`): a zero
of the moment generating function of `U` and `V` would give an interval of zeros of the common one.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal

namespace Kpz.ModeExclusion

/-! ### Exponential moments -/

lemma integrable_conv_left {ν ρ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    {t : ℝ} (h : Integrable (fun x => Real.exp (t * x)) (ν ∗ ρ)) :
    Integrable (fun x => Real.exp (t * x)) ν ∧
      (∫ x, Real.exp (t * x) ∂ν) * ∫ x, Real.exp (t * x) ∂ρ = ∫ x, Real.exp (t * x) ∂(ν ∗ ρ) := by
  have hm : AEMeasurable (fun p : ℝ × ℝ => p.1 + p.2) (ν.prod ρ) := by fun_prop
  have h2 : Integrable (fun p : ℝ × ℝ => Real.exp (t * p.1) * Real.exp (t * p.2)) (ν.prod ρ) := by
    have h3 := (integrable_map_measure (by fun_prop) hm).1 h
    refine h3.congr (ae_of_all _ fun p => ?_)
    simp only [Function.comp, mul_add, Real.exp_add]
  constructor
  · obtain ⟨y, hy⟩ := h2.prod_left_ae.exists
    exact (hy.mul_const (Real.exp (t * y))⁻¹).congr (ae_of_all _ fun x => by
      simp [(Real.exp_pos (t * y)).ne'])
  · rw [← integral_prod_mul, Measure.conv, integral_map hm (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [mul_add, Real.exp_add]

/-- An exponential moment decays at most exponentially in the parameter. -/
lemma exp_moment_lower (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ t : ℝ, Integrable (fun x => Real.exp (t * x)) ρ →
      Real.exp (-(r * |t|)) / 2 ≤ ∫ x, Real.exp (t * x) ∂ρ := by
  have h1 : Tendsto (fun n : ℕ => ρ.real (Icc (-(n : ℝ)) n)) atTop (𝓝 1) := by
    have h2 : Tendsto (fun n : ℕ => ρ (Icc (-(n : ℝ)) n)) atTop (𝓝 (ρ (⋃ n : ℕ, Icc (-(n : ℝ)) n))) :=
      tendsto_measure_iUnion_atTop fun m n hmn => Icc_subset_Icc
        (neg_le_neg (by exact_mod_cast hmn)) (by exact_mod_cast hmn)
    have h3 : (⋃ n : ℕ, Icc (-(n : ℝ)) n) = Set.univ := by
      refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ?_
      obtain ⟨n, hn⟩ := exists_nat_ge |x|
      exact ⟨n, abs_le.1 hn⟩
    rw [h3, measure_univ] at h2
    exact (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h2
  obtain ⟨n, hn⟩ := (h1.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).exists
  refine ⟨n, by positivity, fun t ht => ?_⟩
  have h2 : ∫ x in Icc (-(n : ℝ)) n, Real.exp (-(n * |t|)) ∂ρ ≤
      ∫ x in Icc (-(n : ℝ)) n, Real.exp (t * x) ∂ρ := by
    refine setIntegral_mono_on (integrable_const _).integrableOn ht.integrableOn measurableSet_Icc
      fun x hx => Real.exp_le_exp.2 ?_
    have h3 : |t * x| ≤ |t| * n := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le.2 hx) (abs_nonneg _)
    linarith [neg_abs_le (t * x)]
  rw [setIntegral_const, smul_eq_mul] at h2
  have h4 := setIntegral_le_integral (s := Icc (-(n : ℝ)) n) ht (ae_of_all _ fun x => (Real.exp_pos _).le)
  have h5 := Real.exp_pos (-(n * |t|))
  nlinarith

/-- A summand of a law with Gaussian tails has Gaussian tails. -/
lemma GaussianTails.of_conv {ν ρ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (h : GaussianTails (ν ∗ ρ)) : GaussianTails ν := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨r, hr, h2⟩ := exp_moment_lower ρ
  refine ⟨|C| + r + 1, fun t => ?_⟩
  obtain ⟨h3, h4⟩ := integrable_conv_left (hC t).1
  have h5 := (integrable_conv_left (ν := ρ) (ρ := ν) (by rw [Measure.conv_comm]; exact (hC t).1)).1
  refine ⟨h3, ?_⟩
  have h6 := h2 t h5
  have h7 : 0 ≤ ∫ x, Real.exp (t * x) ∂ν := integral_nonneg fun x => (Real.exp_pos _).le
  have h8 : (∫ x, Real.exp (t * x) ∂ν) * (Real.exp (-(r * |t|)) / 2) ≤ Real.exp (C * (1 + t ^ 2)) :=
    ((mul_le_mul_of_nonneg_left h6 h7).trans h4.le).trans (hC t).2
  have h9 : ∫ x, Real.exp (t * x) ∂ν ≤ 2 * (Real.exp (r * |t|) * Real.exp (C * (1 + t ^ 2))) := by
    have e : Real.exp (r * |t|) * Real.exp (-(r * |t|)) = 1 := by rw [← Real.exp_add]; simp
    have := mul_le_mul_of_nonneg_left h8 (Real.exp_pos (r * |t|)).le
    calc ∫ x, Real.exp (t * x) ∂ν
        = 2 * (Real.exp (r * |t|) *
            ((∫ x, Real.exp (t * x) ∂ν) * (Real.exp (-(r * |t|)) / 2))) := by
          linear_combination (-(∫ x, Real.exp (t * x) ∂ν)) * e
      _ ≤ _ := by linarith
  refine h9.trans ?_
  have h10 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc 2 * (Real.exp (r * |t|) * Real.exp (C * (1 + t ^ 2)))
      ≤ Real.exp 1 * (Real.exp (r * |t|) * Real.exp (C * (1 + t ^ 2))) :=
        mul_le_mul_of_nonneg_right h10 (by positivity)
    _ = Real.exp (1 + (r * |t| + C * (1 + t ^ 2))) := by rw [Real.exp_add, Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.2 (by
        have h11 : |t| ≤ 1 + t ^ 2 := by nlinarith [sq_abs t, sq_nonneg (|t| - 1), abs_nonneg t]
        nlinarith [le_abs_self C, sq_nonneg t, mul_le_mul_of_nonneg_left h11 hr,
          mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity : (0:ℝ) ≤ 1 + t ^ 2)])

lemma gaussianTails_gaussianReal (m : ℝ) (v : ℝ≥0) : GaussianTails (gaussianReal m v) := by
  refine ⟨|m| + v, fun t => ⟨integrable_exp_mul_gaussianReal t, ?_⟩⟩
  have h : ∫ x, Real.exp (t * x) ∂gaussianReal m v = mgf id (gaussianReal m v) t := rfl
  rw [h, mgf_id_gaussianReal]
  refine Real.exp_le_exp.2 ?_
  have h1 : m * t ≤ |m| * |t| := by rw [← abs_mul]; exact le_abs_self _
  have h2 : |t| ≤ 1 + t ^ 2 := by nlinarith [sq_abs t, sq_nonneg (|t| - 1), abs_nonneg t]
  nlinarith [mul_le_mul_of_nonneg_left h2 (abs_nonneg m), v.2, mul_nonneg v.2 (sq_nonneg t),
    show (0:ℝ) ≤ v from v.2]

/-- Every linear combination of two variables with Gaussian tails has Gaussian tails. -/
lemma GaussianTails.combination {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π]
    (h1 : GaussianTails (π.map Prod.fst)) (h2 : GaussianTails (π.map Prod.snd)) (l m : ℝ) :
    GaussianTails (π.map fun p => l * p.1 + m * p.2) := by
  obtain ⟨C, hC⟩ := h1
  obtain ⟨D, hD⟩ := h2
  refine ⟨|C| * (1 + 4 * l ^ 2) + |D| * (1 + 4 * m ^ 2), fun t => ?_⟩
  have e1 := (integrable_map_measure (by fun_prop) (by fun_prop)).1 (hC (2 * (t * l))).1
  have e2 := (integrable_map_measure (by fun_prop) (by fun_prop)).1 (hD (2 * (t * m))).1
  have b1 := (hC (2 * (t * l))).2
  have b2 := (hD (2 * (t * m))).2
  rw [integral_map (by fun_prop) (by fun_prop)] at b1 b2
  have hp : ∀ p : ℝ × ℝ, Real.exp (t * (l * p.1 + m * p.2)) ≤
      (Real.exp (2 * (t * l) * p.1) + Real.exp (2 * (t * m) * p.2)) / 2 := by
    intro p
    have f1 : Real.exp (2 * (t * l) * p.1) = Real.exp (t * l * p.1) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have f2 : Real.exp (2 * (t * m) * p.2) = Real.exp (t * m * p.2) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [show t * (l * p.1 + m * p.2) = t * l * p.1 + t * m * p.2 by ring, Real.exp_add, f1, f2]
    nlinarith [sq_nonneg (Real.exp (t * l * p.1) - Real.exp (t * m * p.2))]
  have hi : Integrable (fun p : ℝ × ℝ => Real.exp (t * (l * p.1 + m * p.2))) π := by
    refine ((e1.add e2).div_const 2).mono' (by fun_prop) (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hp p
  refine ⟨(integrable_map_measure (by fun_prop) (by fun_prop)).2 hi, ?_⟩
  rw [integral_map (by fun_prop) (by fun_prop)]
  have h3 := integral_mono hi ((e1.add e2).div_const 2) hp
  have h4 : ∫ p : ℝ × ℝ, (Real.exp (2 * (t * l) * p.1) + Real.exp (2 * (t * m) * p.2)) / 2 ∂π =
      ((∫ p, Real.exp (2 * (t * l) * p.1) ∂π) + ∫ p, Real.exp (2 * (t * m) * p.2) ∂π) / 2 := by
    rw [integral_div]
    exact congrArg (· / 2) (integral_add e1 e2)
  refine (h3.trans h4.le).trans ?_
  have g1 : Real.exp (C * (1 + (2 * (t * l)) ^ 2)) ≤
      Real.exp ((|C| * (1 + 4 * l ^ 2) + |D| * (1 + 4 * m ^ 2)) * (1 + t ^ 2)) := by
    refine Real.exp_le_exp.2 ?_
    have k1 : C * (1 + (2 * (t * l)) ^ 2) ≤ |C| * (1 + (2 * (t * l)) ^ 2) :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    have k2 : 0 ≤ |C| * (t ^ 2 + 4 * l ^ 2) + |D| * (1 + 4 * m ^ 2) * (1 + t ^ 2) := by positivity
    nlinarith
  have g2 : Real.exp (D * (1 + (2 * (t * m)) ^ 2)) ≤
      Real.exp ((|C| * (1 + 4 * l ^ 2) + |D| * (1 + 4 * m ^ 2)) * (1 + t ^ 2)) := by
    refine Real.exp_le_exp.2 ?_
    have k1 : D * (1 + (2 * (t * m)) ^ 2) ≤ |D| * (1 + (2 * (t * m)) ^ 2) :=
      mul_le_mul_of_nonneg_right (le_abs_self D) (by positivity)
    have k2 : 0 ≤ |D| * (t ^ 2 + 4 * m ^ 2) + |C| * (1 + 4 * l ^ 2) * (1 + t ^ 2) := by positivity
    nlinarith
  linarith

/-! ### Zeros -/

lemma complexMGF_conv (ν ρ : Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] (z : ℂ) :
    complexMGF id (ν ∗ ρ) z = complexMGF id ν z * complexMGF id ρ z := by
  simp only [complexMGF, id]
  rw [← integral_prod_mul, Measure.conv, integral_map (by fun_prop) (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [Complex.ofReal_add, mul_add, Complex.exp_add]

lemma complexMGF_scale (ν : Measure ℝ) (c : ℝ) (z : ℂ) :
    complexMGF id (ν.map fun x => c * x) z = complexMGF id ν (c * z) := by
  simp only [complexMGF, id]
  rw [integral_map (by fun_prop) (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Complex.ofReal_mul]
  ring_nf

/-- If the dilations of `ν` by all numbers in an interval are summands of one law with Gaussian
tails, then `ν` is Gaussian. -/
theorem gaussian_of_dilations {σ ν : Measure ℝ} [IsProbabilityMeasure σ] [IsProbabilityMeasure ν]
    (hσ : GaussianTails σ) {s t : ℝ} (hst : s < t)
    (h : ∀ c ∈ Ioo s t, ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ σ = (ν.map fun x => c * x) ∗ ρ) :
    ∃ (m : ℝ) (v : ℝ≥0), ν = gaussianReal m v := by
  obtain ⟨c, hc, hc0⟩ : ∃ c ∈ Ioo s t, c ≠ 0 := by
    by_cases h0 : (s + t) / 2 = 0
    · exact ⟨(s + 2 * t) / 3, ⟨by linarith, by linarith⟩, by intro h1; linarith⟩
    · exact ⟨(s + t) / 2, ⟨by linarith, by linarith⟩, h0⟩
  -- `ν` has Gaussian tails
  have hν : GaussianTails ν := by
    obtain ⟨ρ, hρ, e⟩ := h c hc
    obtain ⟨C, hC⟩ : GaussianTails (ν.map fun x => c * x) := by rw [e] at hσ; exact hσ.of_conv
    refine ⟨|C| * (1 + (c⁻¹) ^ 2), fun r => ?_⟩
    obtain ⟨h1, h2⟩ := hC (r * c⁻¹)
    have e2 : ∀ x, Real.exp (r * c⁻¹ * (c * x)) = Real.exp (r * x) := fun x => by
      congr 1; field_simp
    rw [integral_map (by fun_prop) (by fun_prop)] at h2
    have h3 := (integrable_map_measure (by fun_prop) (by fun_prop)).1 h1
    simp only [Function.comp_def, e2] at h2 h3
    refine ⟨h3, h2.trans (Real.exp_le_exp.2 ?_)⟩
    have k1 : C * (1 + (r * c⁻¹) ^ 2) ≤ |C| * (1 + (r * c⁻¹) ^ 2) :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    have k2 : 0 ≤ |C| * ((c⁻¹) ^ 2 + r ^ 2) := by positivity
    nlinarith
  refine gaussian_of_zero_free hν fun z hz => ?_
  -- a zero of the transform of `ν` gives a curve of zeros for `σ`
  have hzero : ∀ d ∈ Ioo s t, d ≠ 0 → complexMGF id σ (z / d) = 0 := by
    intro d hd hd0
    obtain ⟨ρ, hρ, e⟩ := h d hd
    have hd1 : (d : ℂ) ≠ 0 := by exact_mod_cast hd0
    rw [e, complexMGF_conv, complexMGF_scale, mul_div_cancel₀ _ hd1, hz, zero_mul]
  have one : ∀ τ : Measure ℝ, IsProbabilityMeasure τ → complexMGF id τ 0 = 1 := fun τ _ => by
    simp [complexMGF]
  have hz0 : z ≠ 0 := by rintro rfl; rw [one ν inferInstance] at hz; exact one_ne_zero hz
  have hfreq : ∃ᶠ w in 𝓝[≠] (z / c : ℂ), complexMGF id σ w = 0 := by
    have ht : Tendsto (fun d : ℝ => z / (d : ℂ)) (𝓝[≠] c) (𝓝[≠] (z / c : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : ContinuousAt (fun d : ℝ => z / (d : ℂ)) c :=
          continuousAt_const.div Complex.continuous_ofReal.continuousAt (by exact_mod_cast hc0)
        exact this.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (isOpen_ne.mem_nhds hc0 : {d : ℝ | d ≠ 0} ∈ 𝓝 c)] with d hd hd0 he
        have hd1 : (d : ℂ) ≠ 0 := by exact_mod_cast hd0
        have hc1 : (c : ℂ) ≠ 0 := by exact_mod_cast hc0
        have he : z / (d : ℂ) = z / c := he
        rw [div_eq_div_iff hd1 hc1] at he
        exact hd (by exact_mod_cast (mul_left_cancel₀ hz0 he).symm)
    refine ht.frequently (Eventually.frequently ?_)
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hc.1 hc.2),
      nhdsWithin_le_nhds (isOpen_ne.mem_nhds hc0 : {d : ℝ | d ≠ 0} ∈ 𝓝 c)] with d hd hd0
    exact hzero d hd hd0
  have hall := (hσ.differentiable.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_univ (mem_univ _) hfreq (mem_univ (0 : ℂ))
  rw [one σ inferInstance] at hall
  exact one_ne_zero hall

/-! ### Probes -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type*}

/-- For every nonzero vector the readings by the probes `ℓ` fill an interval. -/
def Sweeps (ℓ : ι → StrongDual ℝ E) : Prop :=
  ∀ a : E, a ≠ 0 → ∃ s t : ℝ, s < t ∧ Ioo s t ⊆ range fun i => ℓ i a

/-- One probe applied to a pair of vectors. -/
def reading (f : StrongDual ℝ E) : E × E →L[ℝ] ℝ × ℝ := f.prodMap f

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp] lemma reading_apply (f : StrongDual ℝ E) (p : E × E) : reading f p = (f p.1, f p.2) := rfl

/-- The pair `(u a, v a)`. -/
def pairOf (a : E) : ℝ × ℝ →L[ℝ] E × E :=
  (ContinuousLinearMap.toSpanSingleton ℝ a).prodMap (ContinuousLinearMap.toSpanSingleton ℝ a)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp] lemma pairOf_apply (a : E) (p : ℝ × ℝ) : pairOf a p = (p.1 • a, p.2 • a) := by
  rfl

/-- The law `T` of a pair of vectors has the same reading `π` in every probe, with Gaussian
marginals. -/
structure CommonReading (ℓ : ι → StrongDual ℝ E) (T : Measure (E × E)) (π : Measure (ℝ × ℝ)) :
    Prop where
  law : ∀ i, T.map (reading (ℓ i)) = π
  first : IsGaussian (π.map Prod.fst)
  second : IsGaussian (π.map Prod.snd)

lemma dual_apply (L : StrongDual ℝ (ℝ × ℝ)) (p : ℝ × ℝ) : L p = L (1, 0) * p.1 + L (0, 1) * p.2 := by
  have e : p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [e, map_add, map_smul, map_smul]
  simp only [smul_eq_mul]; ring

/-- **An independent summand in a fixed direction is jointly Gaussian** if all probes have a common
reading with Gaussian marginals. -/
theorem factor_gaussian {ℓ : ι → StrongDual ℝ E} (hℓ : Sweeps ℓ) {T : Measure (E × E)}
    {π : Measure (ℝ × ℝ)} (hT : CommonReading ℓ T π) {a : E} (ha : a ≠ 0)
    {ν : Measure (ℝ × ℝ)} {ρ : Measure (E × E)} [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (h : T = ν.map (pairOf a) ∗ ρ) : IsGaussian ν := by
  refine isGaussian_of_map_eq_gaussianReal fun L => ?_
  obtain ⟨s, t, hst, hr⟩ := hℓ a ha
  have p2 : IsProbabilityMeasure T := by rw [h]; infer_instance
  obtain ⟨i₀, -⟩ := hr (show (s + t) / 2 ∈ Ioo s t from ⟨by linarith, by linarith⟩)
  have p4 : IsProbabilityMeasure π := by
    rw [← hT.law i₀]; infer_instance
  have hL := dual_apply L
  have ht : GaussianTails (π.map L) := by
    have h1 : GaussianTails (π.map Prod.fst) := by
      rw [hT.first.eq_gaussianReal]; exact gaussianTails_gaussianReal _ _
    have h2 : GaussianTails (π.map Prod.snd) := by
      rw [hT.second.eq_gaussianReal]; exact gaussianTails_gaussianReal _ _
    have := h1.combination h2 (L (1, 0)) (L (0, 1))
    rwa [show (fun p : ℝ × ℝ => L (1, 0) * p.1 + L (0, 1) * p.2) = L from
      funext fun p => (hL p).symm] at this
  refine gaussian_of_dilations ht hst fun c hc => ?_
  obtain ⟨i, rfl⟩ := hr hc
  refine ⟨ρ.map (L ∘L reading (ℓ i)), inferInstance, ?_⟩
  rw [← hT.law i, h, Measure.map_map (by fun_prop) (by fun_prop), ← ContinuousLinearMap.coe_comp,
    Measure.map_conv_continuousLinearMap, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 2
  funext p
  simp only [Function.comp, ContinuousLinearMap.comp_apply, reading_apply, pairOf_apply, map_smul,
    smul_eq_mul]
  rw [hL, hL p]
  ring

/-- **Independent modes seen by rotated probes.** Let `X` and `Y` be random vectors whose readings
`(ℓ i X, ℓ i Y)` have one common law for all probes `ℓ i`, with Gaussian marginals. Suppose that
`(X, Y)` is the sum of a contribution `(U a, V a)` in a fixed direction `a ≠ 0` and of an independent
rest, which can have any internal dependence. If the probes sweep intervals, the pair `(U, V)` is
jointly Gaussian. -/
theorem independent_mode_gaussian {ℓ : ι → StrongDual ℝ E} (hℓ : Sweeps ℓ) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {S R : Ω → E × E} {W : Ω → ℝ × ℝ}
    (hW : Measurable W) (hR : Measurable R) {a : E} (ha : a ≠ 0) (hind : IndepFun W R P)
    (hS : ∀ ω, S ω = pairOf a (W ω) + R ω) {π : Measure (ℝ × ℝ)}
    (hπ : CommonReading ℓ (P.map S) π) : IsGaussian (P.map W) := by
  have h1 : Measurable fun ω => pairOf a (W ω) := (pairOf a).continuous.measurable.comp hW
  have h2 : IndepFun (fun ω => pairOf a (W ω)) R P :=
    hind.comp (pairOf a).continuous.measurable measurable_id
  refine factor_gaussian hℓ hπ ha (ν := P.map W) (ρ := P.map R) ?_
  rw [show S = (fun ω => pairOf a (W ω)) + R from funext hS, h2.map_add_eq_map_conv_map h1 hR,
    Measure.map_map (by fun_prop) hW]
  rfl

end Kpz.ModeExclusion
