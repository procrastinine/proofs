import Kpz.Mixture.Window
import Kpz.Mixture.UniformScale

/-!
# Mixtures of discrete uniform laws and their rescaled limits

A law `μ` on the line is a mixture of the uniform laws on `{-j, …, j}`, `j = 0, 1, 2, …`, if and
only if, for `X` of law `μ` and an independent uniform variable `U_{1/2}` on `[-1/2, 1/2]`,

`X + U_{1/2}  =(law)  U_{j + 1/2}`  with a random `j ∈ {0, 1, 2, …}`.

This is the identity in law of thm:mixture for `d = 2` (`λ = (2j, 0)`,
`(λ_1 - λ_2 + 1)/2 = j + 1/2`).  It is recorded as `IsHalfMixture μ`, in the form
`E e^{iθX} sinc(θ/2) = E sinc(θ (j + 1/2))` (proof of thm:mixture); `IsHalfMixture.conv_eq` is the identity
in law.

* `dirichlet_sinc`: `(2j+1)⁻¹ Σ_{|k| ≤ j} e^{ikφ} · sinc(φ/2) = sinc((2j+1)φ/2)` (proof of thm:mixture).
* `LadderLaw.isHalfMixture`: laws with the ladder property are of this form.
* `IsHalfMixture.of_tendsto`: the property is closed under weak limits (cor:mixture-limits, proof,
  "Infinite chain").
* `rescaled_limit`: if `X_n` are of this form, `L_n → ∞` and `X_n / L_n → Y` in law, then
  `Y =(law) U_A` for a random half-width `A ≥ 0` (cor:mixture-limits, "Rescaled limits",
  statement and proof, in the case of one uniform variable).
* `rescaled_limit_shape`: every such `Y` is symmetric and unimodal about `0`, and
  `E Y⁴ ≥ (9/5) (E Y²)²` (cor:mixture-limits).
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace Kpz.Mixture
open Kpz.Experiment

/-! ### The Dirichlet kernel -/

lemma sum_cos_mul_sin (j : ℕ) (φ : ℝ) :
    (∑ k ∈ Finset.Icc (-(j : ℤ)) j, Real.cos (φ * k)) * Real.sin (φ / 2) =
      Real.sin ((2 * j + 1) * φ / 2) := by
  induction j with
  | zero => simp
  | succ n ih =>
    have e := sum_Icc_symm_succ (fun k : ℤ => Real.cos (φ * k)) n
    have h := Real.sin_sub_sin ((2 * ((n : ℝ) + 1) + 1) * φ / 2) ((2 * n + 1) * φ / 2)
    have e1 : ((2 * ((n : ℝ) + 1) + 1) * φ / 2 - (2 * n + 1) * φ / 2) / 2 = φ / 2 := by ring
    have e2 : ((2 * ((n : ℝ) + 1) + 1) * φ / 2 + (2 * n + 1) * φ / 2) / 2 = φ * (n + 1) := by ring
    rw [e1, e2] at h
    push_cast at e ⊢
    rw [e, add_mul, add_mul, ih, show φ * -((n : ℝ) + 1) = -(φ * (n + 1)) by ring, Real.cos_neg]
    linarith

lemma sum_sin_symm (j : ℕ) (φ : ℝ) : ∑ k ∈ Finset.Icc (-(j : ℤ)) j, Real.sin (φ * k) = 0 := by
  induction j with
  | zero => simp
  | succ n ih =>
    have e := sum_Icc_symm_succ (fun k : ℤ => Real.sin (φ * k)) n
    push_cast at e ⊢
    rw [e, ih, show φ * -((n : ℝ) + 1) = -(φ * (n + 1)) by ring, Real.sin_neg]
    ring

/-- `(2j+1)⁻¹ Σ_{|k| ≤ j} cos(kφ) · sinc(φ/2) = sinc((2j+1)φ/2)` (proof of thm:mixture). -/
lemma dirichlet_sinc (j : ℕ) (φ : ℝ) :
    1 / (2 * (j : ℝ) + 1) * (∑ k ∈ Finset.Icc (-(j : ℤ)) j, Real.cos (φ * k)) *
        Real.sinc (φ / 2) = Real.sinc ((2 * j + 1) * φ / 2) := by
  have hj : (0 : ℝ) < 2 * j + 1 := by positivity
  by_cases hφ : φ = 0
  · subst hφ
    simp only [zero_mul, Real.cos_zero, mul_zero, zero_div, Real.sinc_zero, mul_one]
    rw [sum_Icc_symm_const]
    field_simp
  · have h1 : φ / 2 ≠ 0 := div_ne_zero hφ two_ne_zero
    have h2 : (2 * (j : ℝ) + 1) * φ / 2 ≠ 0 := div_ne_zero (mul_ne_zero hj.ne' hφ) two_ne_zero
    rw [Real.sinc_of_ne_zero h1, Real.sinc_of_ne_zero h2, ← sum_cos_mul_sin]
    field_simp

/-! ### Characteristic functions of finitely supported laws -/

lemma integral_discrete {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset α)
    (c : α → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i) (a : α → ℝ) (f : ℝ → E) :
    ∫ x, f x ∂(∑ i ∈ s, ENNReal.ofReal (c i) • Measure.dirac (a i)) = ∑ i ∈ s, c i • f (a i) := by
  rw [integral_finsetSum_measure fun i _ =>
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hc i hi)]

lemma charFun_uniformInt (j : ℕ) (φ : ℝ) :
    charFun (uniformInt j) φ =
      ((1 / (2 * (j : ℝ) + 1) * ∑ k ∈ Finset.Icc (-(j : ℤ)) j, Real.cos (φ * k) : ℝ) : ℂ) := by
  have e : ∀ k : ℤ, Complex.exp (φ * ((k : ℝ) : ℂ) * Complex.I) =
      ((Real.cos (φ * k) : ℝ) : ℂ) + ((Real.sin (φ * k) : ℝ) : ℂ) * Complex.I := by
    intro k
    rw [← Complex.ofReal_mul, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [charFun_apply_real, uniformInt, integral_discrete _ _ (fun _ _ => by positivity)]
  simp only [e, Complex.real_smul]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum,
    ← Complex.ofReal_sum, sum_sin_symm]
  push_cast
  ring

lemma integrable_uniformInt {E : Type*} [NormedAddCommGroup E] (j : ℕ) (f : ℝ → E) :
    Integrable f (uniformInt j) :=
  integrable_finsetSum_measure.2 fun _ _ =>
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top

lemma charFun_mixture (n : ℕ) {w : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j) (φ : ℝ) :
    charFun (∑ j ∈ Finset.range (n + 1), ENNReal.ofReal (w j) • uniformInt j) φ =
      ∑ j ∈ Finset.range (n + 1), (w j : ℂ) * charFun (uniformInt j) φ := by
  simp only [charFun_apply_real]
  rw [integral_finsetSum_measure fun j _ =>
    (integrable_uniformInt j _).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hw j), Complex.real_smul]

/-! ### The identity in law `X + U_{1/2} = U_{j + 1/2}` -/

/-- The half-integers `j + 1/2`, `j = 0, 1, 2, …`. -/
def halfInts : Set ℝ := range fun j : ℕ => (j : ℝ) + 1 / 2

lemma isClosed_halfInts : IsClosed halfInts := by
  have e : halfInts = (fun x : ℝ => x - 1 / 2) ⁻¹' range ((↑) : ℕ → ℝ) := by
    ext x
    simp only [halfInts, mem_range, mem_preimage]
    exact ⟨fun ⟨j, hj⟩ => ⟨j, by linarith⟩, fun ⟨j, hj⟩ => ⟨j, by linarith⟩⟩
  rw [e]
  exact Nat.isClosedEmbedding_coe_real.isClosed_range.preimage (by fun_prop)

/-- `X + U_{1/2} =(law) U_{j + 1/2}` for a random `j ∈ {0, 1, 2, …}`, where `X` has law `μ` and
`U_r` is uniform on `[-r, r]`: in terms of characteristic functions,
`E e^{iθX} sinc(θ/2) = E sinc(θ (j + 1/2))` (thm:mixture for `d = 2`, its proof). -/
def IsHalfMixture (μ : Measure ℝ) : Prop :=
  ∃ ρ : ProbabilityMeasure ℝ, (ρ : Measure ℝ) halfInts = 1 ∧
    ∀ θ : ℝ, charFun μ θ * (Real.sinc (θ / 2) : ℂ) =
      ((∫ a, Real.sinc (θ * a) ∂(ρ : Measure ℝ) : ℝ) : ℂ)

/-- The uniform law on `[-1/2, 1/2]`. -/
def unifHalf : Measure ℝ := unifOne.map fun u => u / 2

lemma charFun_unifHalf (θ : ℝ) : charFun unifHalf θ = (Real.sinc (θ / 2) : ℂ) := by
  have e : (fun u : ℝ => u / 2) = ((2⁻¹ : ℝ) * ·) := by funext u; ring
  rw [unifHalf, e, charFun_map_mul, charFun_unifOne]
  congr 2
  ring

/-- The identity in law: the convolution of `μ` with the uniform law on `[-1/2, 1/2]` is a scale
mixture of the uniform law on `[-1, 1]` with half-integer half-widths. -/
theorem IsHalfMixture.conv_eq {μ : Measure ℝ} [IsFiniteMeasure μ] (h : IsHalfMixture μ) :
    ∃ ρ : ProbabilityMeasure ℝ, (ρ : Measure ℝ) halfInts = 1 ∧
      μ ∗ unifHalf = scaleMix (ρ : Measure ℝ) := by
  obtain ⟨ρ, h1, h2⟩ := h
  have : IsProbabilityMeasure unifHalf :=
    inferInstanceAs (IsProbabilityMeasure (unifOne.map fun u => u / 2))
  refine ⟨ρ, h1, Measure.ext_of_charFun (funext fun θ => ?_)⟩
  rw [charFun_conv, charFun_unifHalf, h2, charFun_scaleMix]

/-- A finite mixture of the uniform laws on `{-j, …, j}`. -/
theorem isHalfMixture_of_mixture {n : ℕ} {w : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hsum : ∑ j ∈ Finset.range (n + 1), w j = 1) :
    IsHalfMixture (∑ j ∈ Finset.range (n + 1), ENNReal.ofReal (w j) • uniformInt j) := by
  set ρ : Measure ℝ :=
    ∑ j ∈ Finset.range (n + 1), ENNReal.ofReal (w j) • Measure.dirac ((j : ℝ) + 1 / 2) with hρdef
  have hρ : IsProbabilityMeasure ρ := ⟨by
    rw [hρdef, discrete_apply _ _ (fun j _ => hw j) _ MeasurableSet.univ]
    simp [hsum]⟩
  refine ⟨⟨ρ, hρ⟩, ?_, fun θ => ?_⟩
  · change ρ halfInts = 1
    have hi : ∀ j : ℕ, halfInts.indicator (fun _ => (1 : ℝ)) ((j : ℝ) + 1 / 2) = 1 :=
      fun j => Set.indicator_of_mem (show (j : ℝ) + 1 / 2 ∈ halfInts from ⟨j, rfl⟩) _
    rw [hρdef, discrete_apply _ _ (fun j _ => hw j) _ isClosed_halfInts.measurableSet]
    simp only [hi, mul_one, hsum, ENNReal.ofReal_one]
  · change _ = ((∫ a, Real.sinc (θ * a) ∂ρ : ℝ) : ℂ)
    rw [charFun_mixture n hw, hρdef, integral_discrete _ _ (fun j _ => hw j), Finset.sum_mul]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    have e3 : (2 * (j : ℝ) + 1) * θ / 2 = θ * (j + 1 / 2) := by ring
    rw [charFun_uniformInt, mul_assoc, ← Complex.ofReal_mul, dirichlet_sinc, smul_eq_mul, e3]
    push_cast
    ring

theorem LadderLaw.isHalfMixture {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {W : Matrix ι ι ℂ} {Q : ι → ℝ} {n : ℕ} (h : LadderLaw W Q n)
    (hWu : W.conjTranspose * W = 1) : IsHalfMixture (twoLaw W Q) := by
  rw [h.mixture]
  exact isHalfMixture_of_mixture h.mixWeight_nonneg (h.mixWeight_sum hWu)

/-- The identity in law passes to weak limits (proof of cor:mixture-limits). -/
theorem IsHalfMixture.of_tendsto {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hlim : Tendsto μs atTop (𝓝 μ)) (h : ∀ n, IsHalfMixture (μs n : Measure ℝ)) :
    IsHalfMixture (μ : Measure ℝ) := by
  choose ρ hρ1 hρ2 using h
  have hf : ContinuousAt
      (fun θ : ℝ => charFun (μ : Measure ℝ) θ * (Real.sinc (θ / 2) : ℂ)) 0 :=
    (continuous_charFun.mul (Complex.continuous_ofReal.comp
      (Real.continuous_sinc.comp (continuous_id.div_const 2)))).continuousAt
  obtain ⟨ρ₀, h1, h2⟩ := exists_mixing_of_tendsto (ρ := ρ) hf fun θ => by
    simp only [← hρ2]
    exact (ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 hlim θ).mul_const _
  exact ⟨ρ₀, h2 _ isClosed_halfInts hρ1, h1⟩

/-! ### Rescaled limits -/

/-- If the `X_n` satisfy `X_n + U_{1/2} = U_{j_n + 1/2}`, `L_n → ∞`, and the characteristic
functions of `X_n / L_n` converge to that of a law `ν`, then `ν` is the law of `A U` with `U`
uniform on `[-1, 1]` and an independent `A ≥ 0`. -/
theorem scaleMix_of_rescaled {μs : ℕ → Measure ℝ} (h : ∀ n, IsHalfMixture (μs n)) {L : ℕ → ℝ}
    (hL : Tendsto L atTop atTop) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hlim : ∀ θ, Tendsto (fun n => charFun (μs n) (θ / L n)) atTop (𝓝 (charFun ν θ))) :
    ∃ ρ₀ : ProbabilityMeasure ℝ, (ρ₀ : Measure ℝ) (Iio 0) = 0 ∧
      ν = scaleMix (ρ₀ : Measure ℝ) := by
  choose ρ hρ1 hρ2 using h
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hL.eventually_ge_atTop 0)
  let ρ' : ℕ → ProbabilityMeasure ℝ := fun k => (ρ (k + n₀)).map fun a => a / L (k + n₀)
  have hint : ∀ k θ, ∫ a, Real.sinc (θ * a) ∂(ρ' k : Measure ℝ) =
      ∫ a, Real.sinc (θ / L (k + n₀) * a) ∂(ρ (k + n₀) : Measure ℝ) := by
    intro k θ
    rw [ProbabilityMeasure.toMeasure_map, integral_map (φ := fun a => a / L (k + n₀))
      (measurable_id.div_const _).aemeasurable (f := fun a => Real.sinc (θ * a))
      (Real.continuous_sinc.comp (continuous_const.mul continuous_id)).aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun a => ?_)
    simp only
    congr 1
    ring
  have hconv : ∀ θ, Tendsto
      (fun k => ((∫ a, Real.sinc (θ * a) ∂(ρ' k : Measure ℝ) : ℝ) : ℂ)) atTop
      (𝓝 (charFun ν θ)) := by
    intro θ
    have h1 : Tendsto (fun k => charFun (μs (k + n₀)) (θ / L (k + n₀))) atTop
        (𝓝 (charFun ν θ)) := (hlim θ).comp (tendsto_add_atTop_nat n₀)
    have h3 : Tendsto (fun k => θ / L (k + n₀) / 2) atTop (𝓝 0) := by
      have h4 := ((tendsto_const_nhds (x := θ)).div_atTop
        (hL.comp (tendsto_add_atTop_nat n₀))).div_const 2
      simpa using h4
    have h5 := (Real.continuous_sinc.tendsto 0).comp h3
    rw [Real.sinc_zero] at h5
    have h2 : Tendsto (fun k => ((Real.sinc (θ / L (k + n₀) / 2) : ℝ) : ℂ)) atTop (𝓝 1) := by
      have h6 := (Complex.continuous_ofReal.tendsto _).comp h5
      rw [Complex.ofReal_one] at h6
      exact h6
    have h7 := h1.mul h2
    rw [mul_one] at h7
    refine h7.congr fun k => ?_
    rw [hint, ← hρ2]
  obtain ⟨ρ₀, h1, h2⟩ := scaleMix_of_tendsto hconv
  refine ⟨ρ₀, ?_, h1⟩
  have h3 : (ρ₀ : Measure ℝ) (Ici 0) = 1 := by
    refine h2 (Ici 0) isClosed_Ici fun k => ?_
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (by fun_prop) measurableSet_Ici]
    refine le_antisymm prob_le_one ?_
    rw [← hρ1 (k + n₀)]
    refine measure_mono ?_
    rintro _ ⟨j, rfl⟩
    exact div_nonneg (by positivity) (hn₀ _ (Nat.le_add_left _ _))
  rw [← compl_Ici, prob_compl_eq_zero_iff measurableSet_Ici]
  exact h3

/-- The law of `X / L` when `X` has law `μ`. -/
def rescale (μ : ProbabilityMeasure ℝ) (L : ℝ) : ProbabilityMeasure ℝ := μ.map fun x => x / L

lemma charFun_rescale (μ : ProbabilityMeasure ℝ) (L θ : ℝ) :
    charFun (rescale μ L : Measure ℝ) θ = charFun (μ : Measure ℝ) (θ / L) := by
  have e : (fun x : ℝ => x / L) = ((L⁻¹ : ℝ) * ·) := by funext x; ring
  rw [rescale, ProbabilityMeasure.toMeasure_map, e, charFun_map_mul]
  congr 1
  ring

/-- **Rescaled limits** (cor:mixture-limits, one uniform variable).  If the `X_n`
satisfy `X_n + U_{1/2} = U_{j_n + 1/2}`, `L_n → ∞` and `X_n / L_n → Y` in law, then `Y =(law) A U`
with `U` uniform on `[-1, 1]` and an independent `A ≥ 0`, i.e. `Y =(law) U_A`. -/
theorem rescaled_limit {μs : ℕ → ProbabilityMeasure ℝ}
    (h : ∀ n, IsHalfMixture (μs n : Measure ℝ)) {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    {ν : ProbabilityMeasure ℝ} (hlim : Tendsto (fun n => rescale (μs n) (L n)) atTop (𝓝 ν)) :
    ∃ ρ₀ : ProbabilityMeasure ℝ, (ρ₀ : Measure ℝ) (Iio 0) = 0 ∧
      (ν : Measure ℝ) = scaleMix (ρ₀ : Measure ℝ) :=
  scaleMix_of_rescaled h hL fun θ => by
    have h1 := ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 hlim θ
    simpa only [charFun_rescale] using h1

/-- **Shape of the rescaled limits** (cor:mixture-limits).  Every limit `Y` as in
`rescaled_limit` is symmetric, its distribution function is convex on `(-∞, 0)` and concave on
`(0, ∞)`, and `E Y⁴ ≥ (9/5) (E Y²)²` in `[0, ∞]`. -/
theorem rescaled_limit_shape {μs : ℕ → ProbabilityMeasure ℝ}
    (h : ∀ n, IsHalfMixture (μs n : Measure ℝ)) {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    {ν : ProbabilityMeasure ℝ} (hlim : Tendsto (fun n => rescale (μs n) (L n)) atTop (𝓝 ν)) :
    (ν : Measure ℝ).map Neg.neg = ν ∧
      ConvexOn ℝ (Iio 0) (fun z => (ν : Measure ℝ).real (Iic z)) ∧
      ConcaveOn ℝ (Ioi 0) (fun z => (ν : Measure ℝ).real (Iic z)) ∧
      ENNReal.ofReal (9 / 5) * (∫⁻ y, ENNReal.ofReal (y ^ 2) ∂(ν : Measure ℝ)) ^ 2 ≤
        ∫⁻ y, ENNReal.ofReal (y ^ 4) ∂(ν : Measure ℝ) := by
  obtain ⟨ρ₀, h0, h1⟩ := rescaled_limit h hL hlim
  rw [h1]
  exact ⟨scaleMix_neg _, scaleMix_cdf_convexOn _ h0, scaleMix_cdf_concaveOn _ h0,
    scaleMix_kurtosis _⟩

end Kpz.Mixture
