import Kpz.Singlet.Gauss.Envelope
import Kpz.Singlet.Gauss.TransferLaw
import Kpz.Noise.CauchyChar
import Kpz.Transport.ScalarModel
import Mathlib.Probability.Distributions.Cauchy

/-!
# The frequency law of a charge wave

For the singlet-projector chains with `d ≥ 3` and every Noether charge, a charge wave with wavevector `k` relaxes on the
time scale `1/D_k²` like a diffusion (thm:singlet-spectral (ii)):

  `C(k, τ/D_k²) = Σ_x cos(kx) c_{τ/D_k²}(x) → e^{-𝒟|τ|}`  as `k → 0`      (`singlet_relaxation`),

and the frequency measure `S_k` on the scale `D_k²` converges weakly to the Cauchy law with the density
`𝒟/(π(𝒟² + y²))` (`singlet_lorentzian`).
-/

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory Kpz.Setting Kpz.Rows Kpz.TraceState Matrix
open scoped InnerProductSpace ComplexConjugate NNReal

namespace Kpz.Singlet

/-! ### The Cauchy law -/

/-- The characteristic function of the centred Cauchy law. -/
theorem charFun_cauchyMeasure {γ : ℝ≥0} (hγ : γ ≠ 0) (s : ℝ) :
    charFun (cauchyMeasure 0 γ) s = ((Real.exp (-(γ * |s|)) : ℝ) : ℂ) := by
  have hγ0 : (0 : ℝ) < γ := by positivity
  have h := Kpz.Noise.expAbs_eq_integral (γ * s)
  rw [Kpz.Noise.expAbs, abs_mul, abs_of_pos hγ0] at h
  rw [h, charFun_apply_real, cauchyMeasure_of_scale_ne_zero _ hγ,
    integral_withDensity_eq_integral_toReal_smul (measurable_cauchyPDF 0 γ)
      (ae_of_all _ fun x => (ENNReal.ofReal_lt_top : cauchyPDF 0 γ x < ⊤))]
  have e := Measure.integral_comp_mul_left
    (fun x : ℝ => (cauchyPDF 0 γ x).toReal • Complex.exp (s * x * Complex.I)) (γ : ℝ)
  have e2 : ∫ x : ℝ, (cauchyPDF 0 γ x).toReal • Complex.exp (s * x * Complex.I) =
      (γ : ℝ) • ∫ x : ℝ, (cauchyPDF 0 γ (γ * x)).toReal • Complex.exp (s * ((γ * x : ℝ) : ℂ) * Complex.I) := by
    rw [e, smul_smul, abs_of_pos (inv_pos.2 hγ0), mul_inv_cancel₀ hγ0.ne', one_smul]
  rw [e2, ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only
  rw [cauchyPDF_def, ENNReal.toReal_ofReal (cauchyPDF_pos 0 hγ _).le, cauchyPDFReal_def, smul_smul, Complex.real_smul,
    mul_comm]
  congr 1
  · congr 2; push_cast; ring
  · congr 1
    have h1 : (0 : ℝ) < 1 + y ^ 2 := by positivity
    field_simp; ring

variable {d : ℕ} [NeZero d]

lemma second_cos (k : ℝ) (r : ℤ) : second (fun r : ℤ => Real.cos (k * r)) r = -(Dk k ^ 2 * Real.cos (k * r)) := by
  unfold second
  rw [Kpz.Dk_sq]
  push_cast
  rw [mul_add, mul_sub, mul_one, Real.cos_add, Real.cos_sub]
  ring

lemma integral_cos_gaussianReal (a : ℝ) : ∫ x, Real.cos (a * x) ∂(gaussianReal 0 1) = Real.exp (-(a ^ 2 / 2)) := by
  have h : charFun (gaussianReal 0 1) a = ((Real.exp (-(a ^ 2 / 2)) : ℝ) : ℂ) := by
    rw [charFun_gaussianReal]; push_cast
    congr 1; simp
  rw [charFun_apply_real] at h
  have h2 := congrArg Complex.re h
  rw [Complex.ofReal_re, ← RCLike.re_to_complex, ← integral_re] at h2
  · rw [← h2]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [RCLike.re_to_complex]
    rw [← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]
  · refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

/-- `|k|/D_k → 1` as `k → 0`. -/
lemma tendsto_abs_div_Dk : Tendsto (fun k => |k| / Dk k - 1) (𝓝[≠] 0) (𝓝 0) := by
  have hD0 : ∀ᶠ k in 𝓝[≠] (0 : ℝ), 0 < Dk k := Kpz.Transport.Scalar.Dk_tendsto_pos.eventually self_mem_nhdsWithin
  have hk2 : Tendsto (fun k : ℝ => k ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun k : ℝ => k ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := (continuous_pow 2).tendsto 0
    rw [zero_pow two_ne_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ k : ℝ in 𝓝[≠] 0, |k| ≤ 1 := by
    have : ∀ᶠ k : ℝ in 𝓝 0, |k| ≤ 1 := by
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with k hk
      simpa using hk
    exact this.filter_mono nhdsWithin_le_nhds
  refine squeeze_zero' ?_ ?_ hk2
  · filter_upwards [hD0] with k hk
    rw [sub_nonneg, one_le_div hk]; exact Kpz.Dk_le_abs k
  · filter_upwards [hD0, hsmall] with k hk hk1
    have h1 := Kpz.Dk_ge k (by linarith)
    rw [sub_le_iff_le_add', div_le_iff₀ hk, ← sq_abs]
    obtain ⟨u, hu⟩ : ∃ u, u = |k| := ⟨_, rfl⟩
    have hu0 : 0 ≤ u := by rw [hu]; positivity
    rw [← hu] at h1 hk1 ⊢
    have h2 : (1 + u ^ 2) * (u - u ^ 3 / 16) ≤ (1 + u ^ 2) * Dk k := mul_le_mul_of_nonneg_left h1 (by positivity)
    nlinarith [pow_nonneg hu0 3, pow_nonneg hu0 5, mul_nonneg (pow_nonneg hu0 3) (by nlinarith : 0 ≤ 1 - u ^ 2)]

/-- At time zero `C(k, 0) = 1`. -/
lemma sum_cos_ct_zero {J X : Matrix (Fin d) (Fin d) ℂ} (hX : IsCharge J X) (k : ℝ) :
    ∑' x : ℤ, Real.cos (k * x) * (sBond J).ct X 0 x = 1 := by
  have hχ := Kpz.CurrentBound.chi_pos hX.herm hX.ne_zero
  have h2 : ∀ x : ℤ, Real.cos (k * x) * (sBond J).ct X 0 x = if x = 0 then 1 else 0 := fun x => by
    unfold Bond.ct
    rw [Bond.U_zero, inner_qv_qv hX.herm hX.traceless]
    split_ifs with hx
    · rw [hx, Complex.ofReal_re, div_self hχ.ne', Int.cast_zero, mul_zero, Real.cos_zero, mul_one]
    · simp
  rw [tsum_congr h2, tsum_ite_eq]

/-- **A charge wave and the depth difference**: for `t ≥ 1`, `Σ_x cos(kx) c_t(x)` is close to `E cos(D_k 𝔑/v)`. -/
theorem exists_wave_compare (hd : 3 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {J X : Matrix (Fin d) (Fin d) ℂ}, IsCharge J X → ∀ k t : ℝ, 1 ≤ t →
      |∑' x : ℤ, Real.cos (k * x) * (sBond J).ct X t x -
        pairAvg (d := d) (L := 2 * profN d t) t (fun w w' => Real.cos (Dk k * depY (profN d t) w w'))| ≤
          C * (Dk k ^ 2 * t ^ (15 / 16 : ℝ)) + |k| + C * ((|k| - Dk k) * √t) := by
  have hd0 : 0 < d := by omega
  have hv : 0 < vel d := by have := vel_ge_third hd; linarith
  obtain ⟨C, hC, h⟩ := exists_sum_compare (d := d) hd 0
  obtain ⟨C₁, hC₁, h₁⟩ := pairAvg_depDiff_rpow_le (d := d) (by omega) one_pos
  obtain ⟨A, hA1, hA⟩ := profN_spec (d := d) hd
  refine ⟨max C ((vel d)⁻¹ * (C₁ * √A)), le_max_of_le_left hC, ?_⟩
  intro J X hX k t ht1
  have ht0 : 0 < t := by linarith
  obtain ⟨n1, n2, n3⟩ := hA t ht1
  obtain ⟨n, hn⟩ : ∃ n, n = profN d t := ⟨_, rfl⟩
  have hD0 := Kpz.Dk_nonneg k
  have hkD : 0 ≤ |k| - Dk k := sub_nonneg.2 (Kpz.Dk_le_abs k)
  -- summation by parts
  have e1 := (h hX (φ := fun r : ℤ => Real.cos (k * r)) (K := Dk k ^ 2) (K' := 1) (N := 0)
    (fun r => by
      rw [second_cos, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg _), Real.rpow_zero]
      exact mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (sq_nonneg _))
    (fun r => by rw [pow_zero, mul_one]; exact Real.abs_cos_le_one _) t ht1).2
  have e2 : √t ^ max ((0 : ℝ) + 15 / 8) 0 = t ^ (15 / 16 : ℝ) := by
    rw [max_eq_left (by norm_num), Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le]; norm_num
  rw [e2, ← hn] at e1
  -- the interpolation
  have e3 : |pairAvg (d := d) (L := 2 * n) t (fun w w' => interp (fun r : ℤ => Real.cos (k * r)) (depY n w w')) -
      pairAvg (d := d) (L := 2 * n) t (fun w w' => Real.cos (k * depY n w w'))| ≤ |k| := by
    refine (abs_pairAvg_sub_le _ _ _).trans ?_
    rw [← pairAvg_const (d := d) (L := 2 * n) hd0 t |k|]
    refine pairAvg_mono t fun w w' => ?_
    have := abs_interp_sub_le (f := fun x => Real.cos (k * x)) (f' := fun x => -Real.sin (k * x) * k) (K := |k|)
      (fun x => by simpa using ((hasDerivAt_id x).const_mul k).cos)
      (fun x => by
        rw [abs_mul, abs_neg]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)) one_pos (depY n w w')
    simp only [div_one] at this
    unfold interp
    exact this
  -- `|k|` and `D_k`
  have e4 : |pairAvg (d := d) (L := 2 * n) t (fun w w' => Real.cos (k * depY n w w')) -
      pairAvg (d := d) (L := 2 * n) t (fun w w' => Real.cos (Dk k * depY n w w'))| ≤
        (vel d)⁻¹ * (C₁ * √A) * ((|k| - Dk k) * √t) := by
    refine (abs_pairAvg_sub_le _ _ _).trans ?_
    have h2 : pairAvg (d := d) (L := 2 * n) t (fun w w' =>
        |Real.cos (k * depY n w w') - Real.cos (Dk k * depY n w w')|) ≤
        pairAvg (d := d) (L := 2 * n) t (fun w w' => (|k| - Dk k) * (vel d)⁻¹ *
          |(dep w' n : ℝ) - dep w n| ^ (1 : ℝ)) := by
      refine pairAvg_mono t fun w w' => ?_
      have e6 : Real.cos (k * depY n w w') = Real.cos (|k| * depY n w w') := by
        rcases abs_choice k with h' | h' <;> rw [h']
        rw [neg_mul, Real.cos_neg]
      rw [e6, Real.rpow_one]
      refine (Real.abs_cos_sub_cos_le _ _).trans (le_of_eq ?_)
      rw [← sub_mul, abs_mul, abs_of_nonneg hkD]
      unfold depY
      rw [abs_div, abs_of_pos hv]; ring
    refine h2.trans ?_
    rw [pairAvg_mul_left]
    have h3 := h₁ (2 * n) t n (by omega)
    rw [← Real.sqrt_eq_rpow] at h3
    have h4 : √((n : ℝ) + 1) ≤ √A * √t := by
      rw [← Real.sqrt_mul (by linarith)]; exact Real.sqrt_le_sqrt (by rw [hn]; exact n3)
    refine (mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h4 hC₁)) (by positivity)).trans
      (le_of_eq ?_)
    ring
  have m1 : C * Dk k ^ 2 * t ^ (15 / 16 : ℝ) ≤
      max C ((vel d)⁻¹ * (C₁ * √A)) * (Dk k ^ 2 * t ^ (15 / 16 : ℝ)) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have m2 : (vel d)⁻¹ * (C₁ * √A) * ((|k| - Dk k) * √t) ≤
      max C ((vel d)⁻¹ * (C₁ * √A)) * ((|k| - Dk k) * √t) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  rw [← hn]
  rw [abs_le] at e1 e3 e4 ⊢
  constructor <;> linarith

/-- The mean of `cos(√a · 𝔑/(v√t))` tends to `e^{-𝒟a}`. -/
lemma tendsto_pairAvg_cos (hd : 3 ≤ d) {a : ℝ} (ha0 : 0 ≤ a) :
    Tendsto (fun t => pairAvg (d := d) (L := 2 * profN d t) t
      (fun w w' => Real.cos (√a * (depY (profN d t) w w' / √t)))) atTop (𝓝 (Real.exp (-(diffCoef hd * a)))) := by
  have hlim := tendsto_pairAvg_depY hd (f := fun x => Real.cos (√a * x)) (by fun_prop) (K := 1)
    fun x => Real.abs_cos_le_one _
  have hval : ∫ x, Real.cos (√a * (√(2 * diffCoef hd) * x)) ∂(gaussianReal 0 1) = Real.exp (-(diffCoef hd * a)) := by
    simp only [← mul_assoc]
    rw [integral_cos_gaussianReal, mul_pow, Real.sq_sqrt ha0, Real.sq_sqrt (by
      unfold diffCoef; have := dB_nonneg hd; positivity)]
    congr 1; ring
  rwa [hval] at hlim

/-- `a/D_k² → ∞` as `k → 0`, for `a > 0`. -/
lemma tendsto_div_Dk_sq {a : ℝ} (ha : 0 < a) : Tendsto (fun k => a / Dk k ^ 2) (𝓝[≠] 0) atTop := by
  have hDpos := Kpz.Transport.Scalar.Dk_tendsto_pos
  have h1 : Tendsto (fun k => Dk k ^ 2) (𝓝[≠] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (hDpos.mono_right nhdsWithin_le_nhds).pow 2
      rwa [zero_pow two_ne_zero] at this
    · filter_upwards [hDpos.eventually self_mem_nhdsWithin] with k hk
      exact pow_pos hk 2
  have h2 : Tendsto (fun k => a * (Dk k ^ 2)⁻¹) (𝓝[≠] 0) atTop := (tendsto_inv_nhdsGT_zero.comp h1).const_mul_atTop ha
  exact h2.congr fun k => (div_eq_mul_inv _ _).symm

/-- **Relaxation of a charge wave** (thm:singlet-spectral (ii)): `C(k, τ/D_k²) → e^{-𝒟|τ|}` as `k → 0`. -/
theorem singlet_relaxation (hd : 3 ≤ d) {J X : Matrix (Fin d) (Fin d) ℂ} (hX : IsCharge J X) (τ : ℝ) :
    Tendsto (fun k => ∑' x : ℤ, Real.cos (k * x) * (sBond J).ct X (τ / Dk k ^ 2) x) (𝓝[≠] 0)
      (𝓝 (Real.exp (-(diffCoef hd * |τ|)))) := by
  have hD0 : ∀ᶠ k in 𝓝[≠] (0 : ℝ), 0 < Dk k := Kpz.Transport.Scalar.Dk_tendsto_pos.eventually self_mem_nhdsWithin
  -- it suffices to consider positive times
  have hsym : ∀ k, ∑' x : ℤ, Real.cos (k * x) * (sBond J).ct X (τ / Dk k ^ 2) x =
      ∑' x : ℤ, Real.cos (k * x) * (sBond J).ct X (|τ| / Dk k ^ 2) x := fun k => by
    rcases abs_choice τ with h | h
    · rw [h]
    · rw [h, neg_div]; simp only [hX.ct_neg]
  simp only [hsym]
  obtain ⟨a, ha⟩ : ∃ a, a = |τ| := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  rw [← ha]
  rcases ha0.eq_or_lt with h0 | ha1
  · simp only [← h0, zero_div, sum_cos_ct_zero hX]
    rw [mul_zero, neg_zero, Real.exp_zero]
    exact tendsto_const_nhds
  have hTtop := tendsto_div_Dk_sq ha1
  refine tendsto_of_tendsto_of_dist ((tendsto_pairAvg_cos hd ha0).comp hTtop) ?_
  obtain ⟨C, hC, h⟩ := exists_wave_compare (d := d) hd
  -- the errors
  have hz1 : Tendsto (fun k => C * a * (a / Dk k ^ 2) ^ (-(1 / 16) : ℝ)) (𝓝[≠] 0) (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 16 by norm_num)).comp hTtop).const_mul (C * a)
    rwa [mul_zero] at this
  have hz2 : Tendsto (fun k : ℝ => |k|) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun k : ℝ => |k|) (𝓝 0) (𝓝 |(0 : ℝ)|) := continuous_abs.tendsto 0
    rw [abs_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hz3 := tendsto_abs_div_Dk.const_mul (C * √a)
  rw [mul_zero] at hz3
  have hz := (hz1.add hz2).add hz3
  rw [add_zero, add_zero] at hz
  refine squeeze_zero' (Eventually.of_forall fun t => dist_nonneg) ?_ hz
  filter_upwards [hTtop.eventually_ge_atTop 1, hD0] with k hk1 hDk
  simp only [Function.comp_apply]
  have hts : √(a / Dk k ^ 2) = √a / Dk k := by rw [Real.sqrt_div ha0, Real.sqrt_sq hDk.le]
  have htD : Dk k ^ 2 * (a / Dk k ^ 2) = a := by field_simp
  obtain ⟨t, ht⟩ : ∃ t, t = a / Dk k ^ 2 := ⟨_, rfl⟩
  rw [← ht] at hk1 hts htD ⊢
  have ht0 : 0 < t := by linarith
  have hsa : √a ≠ 0 := (Real.sqrt_pos.2 ha1).ne'
  have e1 := h hX k t hk1
  have e2 : (fun w w' : Config d (2 * profN d t) => Real.cos (Dk k * depY (profN d t) w w')) =
      fun w w' => Real.cos (√a * (depY (profN d t) w w' / √t)) := by
    funext w w'
    rw [hts]; congr 1; field_simp
  have e3 : Dk k ^ 2 * t ^ (15 / 16 : ℝ) = a * t ^ (-(1 / 16) : ℝ) := by
    rw [← htD, mul_assoc]
    congr 1
    rw [← Real.rpow_one_add' ht0.le (by norm_num)]; congr 1; norm_num
  have e4 : (|k| - Dk k) * √t = √a * (|k| / Dk k - 1) := by rw [hts]; field_simp
  rw [e2, e3, e4] at e1
  rw [dist_comm, Real.dist_eq]
  refine e1.trans (le_of_eq ?_)
  ring

/-- The frequency measure `S_k` of a charge wave as a probability measure. -/
def waveLaw {J X : Matrix (Fin d) (Fin d) ℂ} (hX : IsCharge J X) (k : ℝ) : ProbabilityMeasure ℝ :=
  ⟨(sBond J).Sk X k, (sBond J).Sk_prob hX.herm hX.ne_zero hX.traceless k⟩

/-- The centred Cauchy law of width `D` as a probability measure. -/
def cauchyLaw (D : ℝ) : ProbabilityMeasure ℝ := ⟨cauchyMeasure 0 D.toNNReal, inferInstance⟩

lemma charFun_cauchyLaw {D : ℝ} (hD : 0 < D) (s : ℝ) :
    charFun (cauchyLaw D : Measure ℝ) s = ((Real.exp (-(D * |s|)) : ℝ) : ℂ) := by
  unfold cauchyLaw
  rw [ProbabilityMeasure.coe_mk, charFun_cauchyMeasure (by simpa using hD), Real.coe_toNNReal _ hD.le]

lemma diffCoef_pos (hd : 3 ≤ d) : 0 < diffCoef hd := by
  have h := le_diffCoef hd
  have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have : 0 < 2 / ((d : ℝ) ^ 2 - 1) := div_pos (by norm_num) (by nlinarith)
  linarith

/-- **The frequency law of a charge wave** (thm:singlet-spectral (ii)). As `k → 0`, the image of `S_k` under
`ω ↦ ω/D_k²` converges weakly to the Cauchy law with the density `𝒟/(π(𝒟² + y²))`. -/
theorem singlet_lorentzian (hd : 3 ≤ d) {J X : Matrix (Fin d) (Fin d) ℂ} (hX : IsCharge J X) :
    Tendsto (fun k => scaleLaw (Dk k ^ 2)⁻¹ (waveLaw hX k)) (𝓝[≠] 0)
      (𝓝 (cauchyLaw (diffCoef hd))) := by
  have hD := diffCoef_pos hd
  refine tendsto_of_seq_tendsto fun x hx => ?_
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro τ
  have h := (singlet_relaxation hd hX τ).comp hx
  rw [charFun_cauchyLaw hD]
  refine ((Complex.continuous_ofReal.tendsto _).comp h).congr fun n => ?_
  simp only [Function.comp_apply]
  rw [charFun_scaleLaw]
  simp only [waveLaw, ProbabilityMeasure.coe_mk]
  rw [Bond.charFun_Sk_of_even hX.herm hX.ne_zero hX.traceless _
    fun y => singlet_ct_neg hX.unitary hX.herm hX.ne_zero hX.skew _ y, div_eq_inv_mul]

end Kpz.Singlet
