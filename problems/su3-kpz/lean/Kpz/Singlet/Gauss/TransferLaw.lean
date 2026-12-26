import Kpz.Singlet.Gauss.Profile
import Kpz.Singlet.Gauss.ChainMoments

/-!
# The law of the transferred charge

In the two-measurement protocol on the open chain of `2n` sites, the charge transferred through the middle bond
is `F(x'_n) - F(x_n)`. Given the distance `M` of the two positions it is `± S_M`, a sum along the stationary colour
chain (`pairC_cut_law`), and `M` is of the order `√t`. For cuts `n = N(t)` between two constant multiples of `t`,

* `tendsto_chargeLaw`: the law of the charge divided by `√χ t^{1/4}` converges weakly to the law `mixedGauss` of
  `(2𝒟)^{1/4} √|G₁| G₂` with independent standard Gaussians `G₁`, `G₂`;
* `tendsto_charge_moment`: all absolute moments converge.

The limit is not Gaussian: its kurtosis is `3π/2` (`mixedGauss_kurtosis`).
-/

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory Kpz.TraceState
open scoped NNReal ENNReal

namespace Kpz.Singlet

open Branch (chi chi_nonneg)

/-! ### The limit law -/

/-- The law of `√(σ|G₁|) G₂` for independent standard Gaussians `G₁`, `G₂`. -/
def mixedGauss (σ : ℝ) : ProbabilityMeasure ℝ :=
  ⟨((gaussianReal 0 1).prod (gaussianReal 0 1)).map fun p : ℝ × ℝ => √(σ * |p.1|) * p.2,
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance⟩

lemma charFun_mixedGauss {σ : ℝ} (hσ : 0 ≤ σ) (θ : ℝ) :
    charFun (mixedGauss σ : Measure ℝ) θ =
      ((∫ x, Real.exp (-(θ ^ 2 * σ / 2 * |x|)) ∂(gaussianReal 0 1) : ℝ) : ℂ) := by
  have hm : Measurable fun p : ℝ × ℝ => √(σ * |p.1|) * p.2 := by fun_prop
  have hc : Continuous fun x : ℝ => Complex.exp (θ * x * Complex.I) := by fun_prop
  rw [charFun_apply_real, mixedGauss, ProbabilityMeasure.coe_mk, integral_map hm.aemeasurable
    hc.aestronglyMeasurable, integral_prod, ← integral_complex_ofReal]
  · refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have h1 := charFun_gaussianReal (μ := 0) (v := 1) (θ * √(σ * |x|))
    rw [charFun_apply_real] at h1
    have e : (fun y : ℝ => Complex.exp (θ * ((√(σ * |x|) * y : ℝ) : ℂ) * Complex.I)) =
        fun y : ℝ => Complex.exp (((θ * √(σ * |x|) : ℝ) : ℂ) * y * Complex.I) := by
      funext y; congr 1; push_cast; ring
    simp only
    rw [e, h1, Complex.ofReal_exp]
    congr 1
    have h2 : (√(σ * |x|)) ^ 2 = σ * |x| := Real.sq_sqrt (by positivity)
    have h3 : (((√(σ * |x|)) ^ 2 : ℝ) : ℂ) = ((σ * |x| : ℝ) : ℂ) := by rw [h2]
    push_cast at h3 ⊢
    linear_combination (-(θ : ℂ) ^ 2 / 2) * h3
  · refine Integrable.of_bound (C := 1) (by fun_prop) (ae_of_all _ fun p => ?_)
    rw [show (θ : ℂ) * ((√(σ * |p.1|) * p.2 : ℝ) : ℂ) * Complex.I =
      ((θ * (√(σ * |p.1|) * p.2) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

lemma integrable_abs_rpow_gaussianReal {s : ℝ} (hs : 0 < s) :
    Integrable (fun x : ℝ => |x| ^ s) (gaussianReal 0 1) := by
  have h1 := (memLp_id_gaussianReal' (μ := 0) (v := 1) (ENNReal.ofReal s)
    ENNReal.ofReal_ne_top).integrable_norm_rpow (by simpa using hs) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hs.le] at h1
  exact h1

lemma abs_mixed_rpow {σ s : ℝ} (hσ : 0 ≤ σ) (x y : ℝ) :
    |√(σ * |x|) * y| ^ s = σ ^ (s / 2) * (|x| ^ (s / 2) * |y| ^ s) := by
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.mul_rpow (Real.sqrt_nonneg _) (abs_nonneg y),
    Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), Real.mul_rpow hσ (abs_nonneg x),
    show 1 / 2 * s = s / 2 by ring]
  ring

/-- The absolute moments of the limit law are finite. -/
lemma integrable_mixedGauss {σ s : ℝ} (hσ : 0 ≤ σ) (hs : 0 < s) :
    Integrable (fun x : ℝ => |x| ^ s) (mixedGauss σ : Measure ℝ) := by
  have hF : Continuous fun x : ℝ => |x| ^ s := continuous_abs.rpow_const fun x => Or.inr hs.le
  rw [mixedGauss, ProbabilityMeasure.coe_mk, integrable_map_measure hF.aestronglyMeasurable (by fun_prop)]
  have h := ((integrable_abs_rpow_gaussianReal (half_pos hs)).mul_prod
    (integrable_abs_rpow_gaussianReal hs)).const_mul (σ ^ (s / 2))
  refine h.congr (ae_of_all _ fun p => ?_)
  simp only [Function.comp_apply]
  rw [abs_mixed_rpow hσ]

/-- The absolute moments of the limit law. -/
lemma integral_mixedGauss {σ s : ℝ} (hσ : 0 ≤ σ) (hs : 0 < s) :
    ∫ x, |x| ^ s ∂(mixedGauss σ : Measure ℝ) = σ ^ (s / 2) *
      ((∫ x, |x| ^ (s / 2) ∂(gaussianReal 0 1)) * ∫ x, |x| ^ s ∂(gaussianReal 0 1)) := by
  have hF : Continuous fun x : ℝ => |x| ^ s := continuous_abs.rpow_const fun x => Or.inr hs.le
  rw [mixedGauss, ProbabilityMeasure.coe_mk, integral_map (by fun_prop) hF.aestronglyMeasurable,
    ← integral_prod_mul, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun p => abs_mixed_rpow hσ _ _)

/-- The kurtosis of the limit law is `3π/2`, so the limit law is not Gaussian. -/
theorem mixedGauss_kurtosis {σ : ℝ} (hσ : 0 < σ) :
    (∫ x, x ^ 4 ∂(mixedGauss σ : Measure ℝ)) / (∫ x, x ^ 2 ∂(mixedGauss σ : Measure ℝ)) ^ 2 = 3 * Real.pi / 2 := by
  have e4 : ∀ x : ℝ, x ^ 4 = |x| ^ (4 : ℝ) := fun x => by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, show 4 = 2 * 2 by norm_num, pow_mul, pow_mul,
      sq_abs]
  have e2 : ∀ x : ℝ, x ^ 2 = |x| ^ (2 : ℝ) := fun x => by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  have g1 : ∫ x, |x| ^ (1 : ℝ) ∂(gaussianReal 0 1) = √(2 / Real.pi) := by
    simp only [Real.rpow_one]; exact integral_abs_gaussianReal
  have h4 := integral_mixedGauss hσ.le (by norm_num : (0 : ℝ) < 4)
  have h2 := integral_mixedGauss hσ.le (by norm_num : (0 : ℝ) < 2)
  rw [show (4 : ℝ) / 2 = 2 by norm_num, integral_abs_rpow_two_gaussianReal,
    integral_abs_rpow_four_gaussianReal] at h4
  rw [show (2 : ℝ) / 2 = 1 by norm_num, g1, integral_abs_rpow_two_gaussianReal] at h2
  simp only [← e4, ← e2] at h4 h2
  rw [h4, h2, Real.rpow_one, mul_one, mul_pow, Real.sq_sqrt (by positivity), Real.rpow_two]
  have := Real.pi_pos
  field_simp

/-! ### Scaled laws -/

/-- The law of `c x` when `x` has the law `ρ`. -/
def scaleLaw (c : ℝ) (ρ : ProbabilityMeasure ℝ) : ProbabilityMeasure ℝ :=
  ρ.map fun x => c * x

lemma charFun_scaleLaw (c : ℝ) (ρ : ProbabilityMeasure ℝ) (θ : ℝ) :
    charFun (scaleLaw c ρ : Measure ℝ) θ = charFun (ρ : Measure ℝ) (c * θ) :=
  charFun_map_mul c θ

lemma integral_scaleLaw (c : ℝ) (ρ : ProbabilityMeasure ℝ) {F : ℝ → ℝ} (hF : Continuous F) :
    ∫ x, F x ∂(scaleLaw c ρ : Measure ℝ) = ∫ x, F (c * x) ∂(ρ : Measure ℝ) :=
  integral_map (φ := fun x => c * x) (by fun_prop) hF.aestronglyMeasurable

lemma integrable_scaleLaw (c : ℝ) (ρ : ProbabilityMeasure ℝ) {F : ℝ → ℝ} (hF : Continuous F) :
    Integrable F (scaleLaw c ρ : Measure ℝ) ↔ Integrable (fun x => F (c * x)) (ρ : Measure ℝ) :=
  integrable_map_measure (f := fun x => c * x) hF.aestronglyMeasurable (by fun_prop)

/-- If the laws on the scale `√χ t^{1/4}` converge to the mixed Gaussian law and the even moments grow at most
like `t^{k/2}`, then all absolute moments converge. -/
theorem tendsto_scaled_moment {ρ : ℝ → ProbabilityMeasure ℝ} {χ σ : ℝ} (hχ : 0 < χ) (hσ : 0 ≤ σ)
    (hw : Tendsto (fun t => scaleLaw (√χ * t ^ (1 / 4 : ℝ))⁻¹ (ρ t)) atTop (𝓝 (mixedGauss σ)))
    (hk : ∀ k : ℕ, ∃ C : ℝ, ∀ᶠ t in atTop, Integrable (fun x : ℝ => x ^ (2 * k)) (ρ t : Measure ℝ) ∧
      ∫ x, x ^ (2 * k) ∂(ρ t : Measure ℝ) ≤ C * t ^ ((k : ℝ) / 2)) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun t => (∫ x, |x| ^ s ∂(ρ t : Measure ℝ)) / (χ ^ (s / 2) * t ^ (s / 4))) atTop
      (𝓝 (σ ^ (s / 2) * ((∫ x, |x| ^ (s / 2) ∂(gaussianReal 0 1)) * ∫ x, |x| ^ s ∂(gaussianReal 0 1)))) := by
  have hF : Continuous fun x : ℝ => |x| ^ s := continuous_abs.rpow_const fun x => Or.inr hs.le
  have hsq : ∀ x : ℝ, (|x| ^ s) ^ 2 = |x| ^ (2 * s) := fun x => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg x)]; congr 1; push_cast; ring
  have hF2 : Continuous fun x : ℝ => |x| ^ (2 * s) := continuous_abs.rpow_const fun x => Or.inr (by positivity)
  have hsχ : 0 < √χ := Real.sqrt_pos.2 hχ
  obtain ⟨k, hks⟩ := exists_nat_gt s
  obtain ⟨C, hC⟩ := hk k
  have h := tendsto_integral_of_sq_bound hw hF (fun x => by positivity) (C := 1 + C / χ ^ k) ?_ ?_
  · rw [integral_mixedGauss hσ hs] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have h4 := Real.rpow_pos_of_pos ht (1 / 4 : ℝ)
    rw [integral_scaleLaw _ _ hF, div_eq_inv_mul (∫ x, |x| ^ s ∂(ρ t : Measure ℝ)), ← integral_const_mul]
    congr 1; funext x
    rw [abs_mul, abs_inv, abs_of_pos (mul_pos hsχ h4), Real.mul_rpow (by positivity) (abs_nonneg x),
      Real.inv_rpow (by positivity), Real.mul_rpow hsχ.le h4.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hχ.le,
      ← Real.rpow_mul ht.le, show 1 / 2 * s = s / 2 by ring, show 1 / 4 * s = s / 4 by ring]
  · filter_upwards [hC, eventually_gt_atTop (0 : ℝ)] with t hCt ht0
    simp only [hsq]
    have h4 := Real.rpow_pos_of_pos ht0 (1 / 4 : ℝ)
    obtain ⟨D, hD⟩ : ∃ D, D = √χ * t ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
    have hD0 : 0 < D := by rw [hD]; positivity
    have hD2 : D ^ (2 * k) = χ ^ k * t ^ ((k : ℝ) / 2) := by
      rw [hD, mul_pow, pow_mul, Real.sq_sqrt hχ.le, ← Real.rpow_natCast (t ^ (1 / 4 : ℝ)), ← Real.rpow_mul ht0.le]
      congr 2; push_cast; ring
    have hpt : ∀ x : ℝ, |D⁻¹ * x| ^ (2 * s) ≤ 1 + (D ^ (2 * k))⁻¹ * x ^ (2 * k) := fun x => by
      obtain ⟨y, hy⟩ : ∃ y, y = D⁻¹ * x := ⟨_, rfl⟩
      have e : (D ^ (2 * k))⁻¹ * x ^ (2 * k) = |y| ^ (2 * k) := by
        rw [pow_mul |y|, sq_abs, ← pow_mul, hy, mul_pow, inv_pow]
      rw [e, ← hy]
      rcases le_total |y| 1 with h | h
      · have := Real.rpow_le_one (abs_nonneg y) h (by positivity : 0 ≤ 2 * s)
        have h' : 0 ≤ |y| ^ (2 * k) := by positivity
        linarith
      · have := Real.rpow_le_rpow_of_exponent_le h (by push_cast; linarith : 2 * s ≤ ((2 * k : ℕ) : ℝ))
        rw [Real.rpow_natCast] at this
        linarith
    have hdom : Integrable (fun x : ℝ => 1 + (D ^ (2 * k))⁻¹ * x ^ (2 * k)) (ρ t : Measure ℝ) :=
      (integrable_const _).add (hCt.1.const_mul _)
    have hi : Integrable (fun x : ℝ => |D⁻¹ * x| ^ (2 * s)) (ρ t : Measure ℝ) := by
      refine hdom.mono' (hF2.comp (continuous_const.mul continuous_id)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (by positivity)]; exact hpt x
    rw [← hD, integrable_scaleLaw _ _ hF2, integral_scaleLaw _ _ hF2]
    refine ⟨hi, (integral_mono hi hdom hpt).trans ?_⟩
    rw [integral_add (integrable_const _) (hCt.1.const_mul _), integral_const, integral_const_mul, probReal_univ,
      one_smul]
    refine add_le_add_right ?_ 1
    have h3 : 0 < t ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos ht0 _
    have h5 : 0 < χ ^ k := pow_pos hχ k
    refine (mul_le_mul_of_nonneg_left hCt.2 (by positivity)).trans (le_of_eq ?_)
    rw [hD2]; field_simp
  · simp only [hsq]
    exact integrable_mixedGauss hσ (by positivity)

/-! ### A uniform central limit estimate for the colour chain -/

namespace Colour

variable {d : ℕ} (q : Fin d → ℝ)

lemma norm_exp_I_mul (s x : ℝ) : ‖Complex.exp (Complex.I * (s : ℂ) * (x : ℂ))‖ = 1 := by
  rw [show Complex.I * (s : ℂ) * (x : ℂ) = ((s * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

lemma norm_chf_le (hd : 2 ≤ d) (s : ℝ) (M : ℕ) :
    ‖cE M (fun c => Complex.exp (Complex.I * (s : ℂ) * (Sm q M c : ℂ)))‖ ≤ 1 := by
  refine (norm_cE_le hd M _).trans ?_
  simp only [norm_exp_I_mul]
  exact (cER_one hd M).le

/-- For a short chain and a small frequency the characteristic function is close to `1`. -/
lemma norm_chf_sub_one_le (hd : 2 ≤ d) (s : ℝ) (M : ℕ) :
    ‖cE M (fun c => Complex.exp (Complex.I * (s : ℂ) * (Sm q M c : ℂ))) - 1‖ ≤ |s| * (M * qn q) := by
  have e : cE M (fun c => Complex.exp (Complex.I * (s : ℂ) * (Sm q M c : ℂ))) - 1 =
      cE M (fun c => Complex.exp (Complex.I * (s : ℂ) * (Sm q M c : ℂ)) + (-1)) := by
    have h := cE_smul (d := d) M (-1) fun _ => (1 : ℂ)
    rw [cE_one hd, mul_one] at h
    rw [cE_add, h]; ring
  rw [e]
  refine (norm_cE_le hd M _).trans ?_
  have h1 : ∀ c : Fin M → Fin d, ‖Complex.exp (Complex.I * (s : ℂ) * (Sm q M c : ℂ)) + (-1)‖ ≤
      |s| * (M * qn q) * 1 := fun c => by
    rw [← sub_eq_add_neg, show Complex.I * (s : ℂ) * (Sm q M c : ℂ) =
      Complex.I * ((s * Sm q M c : ℝ) : ℂ) by push_cast; ring, mul_one]
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_Sm_le q M c) (abs_nonneg s)
  refine (cER_mono hd M h1).trans ?_
  rw [cER_smul, cER_one hd, mul_one]

/-- **The central limit theorem for the colour chain, uniformly in the length**: for small frequencies `s` and all
lengths `M` with `s² χ M / v ≤ K²`, the characteristic function of `S_M` at `s` is close to `e^{-s² χ M/(2v)}`. -/
theorem exists_uniform_clt (hd : 3 ≤ d) (hq : ∑ a, q a = 0) (hχ : 0 < chi q) {K : ℝ} (hK : 0 ≤ K) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ (s : ℝ) (M : ℕ), |s| ≤ δ → s ^ 2 * chi q * M / vel d ≤ K ^ 2 →
      ‖cE M (fun c => Complex.exp (Complex.I * (s : ℂ) * (Sm q M c : ℂ))) -
        ((Real.exp (-(s ^ 2 * chi q * M / vel d / 2)) : ℝ) : ℂ)‖ ≤ ε := by
  have hd2 : 2 ≤ d := by omega
  have hv := vel_pos hd
  have hQ := qn_nonneg q
  obtain ⟨C, hC⟩ : ∃ C, C = 8 / 9 * (K * √(vel d / chi q) * qn q) ^ 3 + K ^ 4 / 2 + 3 * K ^ 2 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ := ((tendsto_chf_err K C).eventually (gt_mem_nhds hε)).exists_forall_of_atTop
  obtain ⟨m1, hm1⟩ : ∃ m1, m1 = max m (max 1 ⌈2 * (K * √(vel d / chi q)) * qn q + K ^ 2⌉₊) := ⟨_, rfl⟩
  obtain ⟨M0, hM0⟩ : ∃ M0 : ℝ, M0 = ((m1 : ℝ) + 1) ^ 16 := ⟨_, rfl⟩
  have hM00 : 0 < M0 := by rw [hM0]; positivity
  obtain ⟨B, hB⟩ : ∃ B, B = M0 * qn q + chi q * M0 / vel d / 2 := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  refine ⟨min 1 (ε / (B + 1)), lt_min one_pos (by positivity), fun s M hs hsM => ?_⟩
  have hs1 : |s| ≤ 1 := hs.trans (min_le_left _ _)
  have hs2 : |s| * (B + 1) ≤ ε := (le_div_iff₀ (by positivity)).1 (hs.trans (min_le_right _ _))
  by_cases hr : m1 ≤ r16 M
  · -- long chains
    have hr1 : 1 ≤ r16 M := le_trans (by rw [hm1]; exact (le_max_left _ _).trans (le_max_right _ _)) hr
    have hMpos : 0 < M := by
      have := (r16_spec M).1
      have h2 : 1 ≤ r16 M ^ 16 := Nat.one_le_pow _ _ hr1
      omega
    have hMr : (0 : ℝ) < M := by exact_mod_cast hMpos
    obtain ⟨σ, hσ⟩ : ∃ σ, σ = √(chi q * M / vel d) := ⟨_, rfl⟩
    have hσ0 : 0 < σ := by rw [hσ]; exact Real.sqrt_pos.2 (by positivity)
    have hσ2 : σ ^ 2 = chi q * M / vel d := by rw [hσ]; exact Real.sq_sqrt (by positivity)
    obtain ⟨u, hu⟩ : ∃ u, u = s * σ := ⟨_, rfl⟩
    have hu2 : u ^ 2 = s ^ 2 * chi q * M / vel d := by rw [hu, mul_pow, hσ2]; ring
    have huK : |u| ≤ K := abs_le_of_sq_le_sq (by rw [hu2]; exact hsM) hK
    have hsu : u / √(chi q * M / vel d) = s := by rw [← hσ, hu]; field_simp
    have hceil : 2 * (K * √(vel d / chi q)) * qn q + K ^ 2 ≤ r16 M := by
      refine (Nat.le_ceil _).trans (Nat.cast_le.2 (le_trans ?_ hr))
      rw [hm1]; exact (le_max_right _ _).trans (le_max_right _ _)
    have hs0 := Real.sqrt_nonneg (vel d / chi q)
    have h1 : |u| * √(vel d / chi q) * qn q ≤ K * √(vel d / chi q) * qn q :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right huK hs0) hQ
    have h1' : 0 ≤ |u| * √(vel d / chi q) * qn q := by positivity
    have h2 : u ^ 2 ≤ K ^ 2 := by rw [hu2]; exact hsM
    have h := chf_err_le q hd hq hχ u M hr1 (by linarith)
    rw [hsu, hu2] at h
    refine h.trans (le_trans ?_ (hm (r16 M) (le_trans (by rw [hm1]; exact le_max_left _ _) hr)).le)
    have hr0 : (0 : ℝ) < r16 M := by exact_mod_cast hr1
    have h3 : |u| * √(5 / r16 M) ≤ K * √(5 / r16 M) := mul_le_mul_of_nonneg_right huK (Real.sqrt_nonneg _)
    have h4 : 8 / 9 * (|u| * √(vel d / chi q) * qn q) ^ 3 + u ^ 4 / 2 + 3 * (s ^ 2 * chi q * M / vel d) ≤ C := by
      have a1 := pow_le_pow_left₀ h1' h1 3
      have a2 : u ^ 4 ≤ K ^ 4 := by
        have := pow_le_pow_left₀ (sq_nonneg u) h2 2
        nlinarith
      rw [hC]; linarith
    have h5 := div_le_div_of_nonneg_right h4 hr0.le
    linarith
  · -- short chains
    have hMle : (M : ℝ) ≤ M0 := by
      have h1 := (r16_spec M).2
      have h2 : (r16 M + 1) ^ 16 ≤ (m1 + 1) ^ 16 := Nat.pow_le_pow_left (by omega) 16
      rw [hM0]
      exact_mod_cast (h1.le.trans h2)
    have h1 := norm_chf_sub_one_le q hd2 s M
    have hx0 : 0 ≤ s ^ 2 * chi q * M / vel d / 2 := by positivity
    have h2 : ‖(1 : ℂ) - ((Real.exp (-(s ^ 2 * chi q * M / vel d / 2)) : ℝ) : ℂ)‖ ≤
        s ^ 2 * chi q * M / vel d / 2 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
      · linarith [Real.add_one_le_exp (-(s ^ 2 * chi q * M / vel d / 2))]
      · linarith [Real.exp_le_one_iff.2 (neg_nonpos.2 hx0)]
    have h3 : |s| * (M * qn q) ≤ |s| * (M0 * qn q) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hMle hQ) (abs_nonneg s)
    have h4 : s ^ 2 * chi q * M / vel d / 2 ≤ |s| * (chi q * M0 / vel d / 2) := by
      have a1 : s ^ 2 ≤ |s| := by rw [← sq_abs]; nlinarith [abs_nonneg s]
      have a2 : chi q * M / vel d / 2 ≤ chi q * M0 / vel d / 2 := by gcongr
      have a3 : 0 ≤ chi q * M / vel d / 2 := by positivity
      calc s ^ 2 * chi q * M / vel d / 2 = s ^ 2 * (chi q * M / vel d / 2) := by ring
        _ ≤ |s| * (chi q * M0 / vel d / 2) := mul_le_mul a1 a2 a3 (abs_nonneg s)
    refine (norm_sub_le_norm_sub_add_norm_sub _ 1 _).trans ?_
    have h5 : |s| * (M0 * qn q) + |s| * (chi q * M0 / vel d / 2) = |s| * B := by rw [hB]; ring
    nlinarith [abs_nonneg s]

end Colour

/-! ### The transferred charge -/

section Transfer

variable {d L : ℕ} [NeZero d]

omit [NeZero d] in
lemma pairC_ofReal (t : ℝ) (F : Config d L → Config d L → ℝ) :
    pairC t (fun w w' => (F w w' : ℂ)) = ((pairAvg t F : ℝ) : ℂ) := by
  unfold pairC pairAvg; push_cast; rfl

omit [NeZero d] in
lemma pairC_sub (t : ℝ) (F G : Config d L → Config d L → ℂ) :
    pairC t F - pairC t G = pairC t fun w w' => F w w' - G w w' := by
  unfold pairC
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun w' _ => by ring

omit [NeZero d] in
lemma norm_pairC_le (t : ℝ) (F : Config d L → Config d L → ℂ) :
    ‖pairC t F‖ ≤ pairAvg t fun w w' => ‖F w w'‖ := by
  unfold pairC pairAvg
  rw [norm_div, norm_pow, Complex.norm_natCast]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun w' _ => ?_))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (tw_nonneg _ _ _ _)]

omit [NeZero d] in
lemma charFun_pairLaw (t : ℝ) (f : Config d L → Config d L → ℝ) (θ : ℝ) :
    charFun (pairLaw t f) θ = pairC t fun w w' => Complex.exp (θ * (f w w' : ℂ) * Complex.I) := by
  rw [charFun_apply_real,
    integral_pairLaw_smul t _ (by fun_prop : Continuous fun x : ℝ => Complex.exp (θ * x * Complex.I)).stronglyMeasurable,
    pairC, Finset.sum_div]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun w' _ => ?_
  rw [Complex.real_smul]; push_cast; ring

/-- The charge transferred through the cut `n` of the open chain of `L` sites. -/
def cutDiff (q : Fin d → ℝ) (L n : ℕ) (w w' : Config d L) : ℝ := altSum q (stk w' n) - altSum q (stk w n)

/-- The law of the charge transferred through the cut `n` of the open chain of `L` sites, in the two-measurement
protocol at time `t`. -/
def cutLaw (q : Fin d → ℝ) (L n : ℕ) (t : ℝ) : ProbabilityMeasure ℝ := ⟨pairLaw t (cutDiff q L n), inferInstance⟩

/-- The law of the charge transferred through the middle bond of `2n` sites, on the scale `√χ t^{1/4}`. -/
def chargeLaw (q : Fin d → ℝ) (n : ℕ) (t : ℝ) : ProbabilityMeasure ℝ :=
  scaleLaw (√(chi q) * t ^ (1 / 4 : ℝ))⁻¹ (cutLaw q (2 * n) n t)

lemma charFun_chargeLaw (q : Fin d → ℝ) (n : ℕ) (t θ : ℝ) :
    charFun (chargeLaw q n t : Measure ℝ) θ = pairC (d := d) (L := 2 * n) t fun w w' =>
      Complex.exp (θ * (((altSum q (stk w' n) - altSum q (stk w n)) / (√(chi q) * t ^ (1 / 4 : ℝ)) : ℝ) : ℂ) *
        Complex.I) := by
  rw [chargeLaw, charFun_scaleLaw, cutLaw, ProbabilityMeasure.coe_mk, charFun_pairLaw]
  refine congrArg (pairC t) ?_
  funext w w'
  refine congrArg Complex.exp ?_
  unfold cutDiff
  push_cast; ring

/-- The mean distance of the two positions at the middle cut. -/
lemma exists_mean_tdist_le (hd : 3 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (t : ℝ),
    pairAvg (d := d) (L := 2 * n) t (fun w w' =>
      |(tdist (stk w n) (stk w' n) : ℝ) - (|(dep w' n : ℝ) - dep w n|)|) ≤ C ∧
    pairAvg (d := d) (L := 2 * n) t (fun w w' => (tdist (stk w n) (stk w' n) : ℝ)) ≤ C * √((n : ℝ) + 1) := by
  obtain ⟨C1, hC1, h1⟩ := pairAvg_depDiff_rpow_le (d := d) (by omega) one_pos
  have hK : 0 ≤ 4 * powGeom 1 + 2 * depthK := by
    have h := pairAvg_abs_tdist_sub_le (d := d) (L := 0) hd le_rfl le_rfl 0
    rw [sub_self, abs_zero, Real.sqrt_zero, mul_zero, mul_zero, add_zero] at h
    exact (pairAvg_nonneg (by omega) 0 fun w w' => abs_nonneg _).trans h
  refine ⟨4 * powGeom 1 + 2 * depthK + C1, by positivity, fun n t => ?_⟩
  have h := pairAvg_abs_tdist_sub_le (d := d) (L := 2 * n) hd (by omega : n ≤ 2 * n) (by omega : n ≤ 2 * n) t
  simp only [sub_self, abs_zero, Real.sqrt_zero, mul_zero, add_zero, zero_sub, abs_neg] at h
  refine ⟨h.trans (by linarith), ?_⟩
  have h2 := h1 (2 * n) t n (by omega)
  simp only [Real.rpow_one] at h2
  rw [← Real.sqrt_eq_rpow] at h2
  have h3 := pairAvg_mono t (f := fun w w' : Config d (2 * n) => (tdist (stk w n) (stk w' n) : ℝ))
    (g := fun w w' => |(tdist (stk w n) (stk w' n) : ℝ) - (|(dep w' n : ℝ) - dep w n|)| +
      |(dep w' n : ℝ) - dep w n|) fun w w' => by
    linarith [le_abs_self ((tdist (stk w n) (stk w' n) : ℝ) - (|(dep w' n : ℝ) - dep w n|))]
  rw [pairAvg_add] at h3
  have h4 : 1 ≤ √((n : ℝ) + 1) := Real.one_le_sqrt.2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
  nlinarith

lemma sqrt_two_diffCoef (hd : 3 ≤ d) : √(2 * diffCoef hd) = √(dB hd) / vel d := by
  have hv := Colour.vel_pos hd
  rw [diffCoef, show 2 * (dB hd / (2 * vel d ^ 2)) = dB hd / vel d ^ 2 by field_simp,
    Real.sqrt_div (dB_nonneg hd), Real.sqrt_sq hv.le]

/-- The characteristic function of the transferred charge. -/
theorem tendsto_charFun_charge (hd : 3 ≤ d) {q : Fin d → ℝ} (hq : ∑ a, q a = 0) (hχ : 0 < chi q) {A : ℝ}
    (N : ℝ → ℕ) (hN : ∀ᶠ t in atTop, depthRate d * t ≤ N t ∧ (N t : ℝ) ≤ A * t) (θ : ℝ) :
    Tendsto (fun t => charFun (chargeLaw q (N t) t : Measure ℝ) θ) atTop
      (𝓝 (charFun (mixedGauss √(2 * diffCoef hd) : Measure ℝ) θ)) := by
  have hd2 : 2 ≤ d := by omega
  have hd0 : 0 < d := by omega
  have hv := Colour.vel_pos hd
  have hA : 0 ≤ A := by
    obtain ⟨t, ht, ht1⟩ := (hN.and (eventually_gt_atTop (0 : ℝ))).exists
    have h1 := (mul_pos (depthRate_pos (d := d)) ht1).le.trans (ht.1.trans ht.2)
    exact nonneg_of_mul_nonneg_left h1 ht1
  obtain ⟨C, hC0, hC⟩ := exists_mean_tdist_le (d := d) hd
  obtain ⟨c, hc⟩ : ∃ c, c = θ ^ 2 / vel d / 2 := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  -- the limit
  have hlim : charFun (mixedGauss √(2 * diffCoef hd) : Measure ℝ) θ =
      ((∫ x, Real.exp (-(c * |x|)) ∂(depthGauss hd : Measure ℝ) : ℝ) : ℂ) := by
    rw [charFun_mixedGauss (Real.sqrt_nonneg _), depthGauss, ProbabilityMeasure.coe_mk,
      gaussianReal_toNNReal_eq_map (dB_nonneg hd), integral_map (by fun_prop)
      (by fun_prop : Continuous fun x : ℝ => Real.exp (-(c * |x|))).aestronglyMeasurable]
    congr 2; funext x
    rw [sqrt_two_diffCoef, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), hc]
    congr 2; ring
  have hD : Tendsto (fun t => ((pairAvg t (fun w w' : Config d (2 * N t) =>
      Real.exp (-(c * |depthDiff (N t) t w w'|))) : ℝ) : ℂ)) atTop
      (𝓝 (charFun (mixedGauss √(2 * diffCoef hd) : Measure ℝ) θ)) := by
    rw [hlim]
    refine (Complex.continuous_ofReal.tendsto _).comp ?_
    have hcont : Continuous fun x : ℝ => Real.exp (-(c * |x|)) := by fun_prop
    have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 (tendsto_depthLaw hd N hN))
      (BoundedContinuousFunction.ofNormedAddCommGroup (fun x : ℝ => Real.exp (-(c * |x|))) hcont 1 fun x => by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
    refine h.congr fun t => ?_
    simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup, depthLaw, ProbabilityMeasure.coe_mk]
    exact integral_pairLaw t _ hcont.measurable
  -- the comparison
  suffices hdiff : Tendsto (fun t => charFun (chargeLaw q (N t) t : Measure ℝ) θ -
      ((pairAvg t (fun w w' : Config d (2 * N t) => Real.exp (-(c * |depthDiff (N t) t w w'|))) : ℝ) : ℂ))
      atTop (𝓝 0) by
    have := hdiff.add hD
    simpa using this
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨C', hC'⟩ : ∃ C', C' = C * √(A + 1) := ⟨_, rfl⟩
  have hC'0 : 0 ≤ C' := by rw [hC']; positivity
  obtain ⟨K, hK⟩ : ∃ K, K = √(8 * (θ ^ 2 / vel d * C' + 1) / ε) := ⟨_, rfl⟩
  have hK2 : K ^ 2 = 8 * (θ ^ 2 / vel d * C' + 1) / ε := by rw [hK]; exact Real.sq_sqrt (by positivity)
  have hK2pos : 0 < K ^ 2 := by rw [hK2]; positivity
  obtain ⟨δ, hδ, hclt⟩ := Colour.exists_uniform_clt q hd hq hχ (K := K) (by rw [hK]; positivity)
    (show 0 < ε / 4 by positivity)
  have hr4 : Tendsto (fun t : ℝ => t ^ (1 / 4 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
  have hsq : Tendsto (fun t : ℝ => √t) atTop atTop := Real.tendsto_sqrt_atTop
  filter_upwards [hN, eventually_ge_atTop (1 : ℝ), hr4.eventually_ge_atTop (|θ| / (√(chi q) * δ)),
    hsq.eventually_ge_atTop (4 * (c * C + 1) / ε)] with t hNt ht1 ht4 hts
  have ht0 : 0 < t := by linarith
  have hst : 0 < √t := Real.sqrt_pos.2 ht0
  have hq4 : 0 < t ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos ht0 _
  have hq42 : (t ^ (1 / 4 : ℝ)) ^ 2 = √t := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le, Real.sqrt_eq_rpow]; norm_num
  have hsχ : 0 < √(chi q) := Real.sqrt_pos.2 hχ
  have hsχ2 : √(chi q) ^ 2 = chi q := Real.sq_sqrt hχ.le
  obtain ⟨s, hs⟩ : ∃ s, s = θ / (√(chi q) * t ^ (1 / 4 : ℝ)) := ⟨_, rfl⟩
  have hsδ : |s| ≤ δ := by
    rw [hs, abs_div, abs_of_pos (mul_pos hsχ hq4), div_le_iff₀ (mul_pos hsχ hq4)]
    rw [div_le_iff₀ (mul_pos hsχ hδ)] at ht4
    linarith
  have hs2 : ∀ M : ℕ, s ^ 2 * chi q * M / vel d = θ ^ 2 / vel d * (M / √t) := fun M => by
    rw [hs, div_pow, mul_pow, hsχ2, hq42]; field_simp
  obtain ⟨hm1, hm2⟩ := hC (N t) t
  have hm2' : pairAvg t (fun w w' : Config d (2 * N t) => (tdist (stk w (N t)) (stk w' (N t)) : ℝ)) ≤ C' * √t := by
    refine hm2.trans ?_
    rw [hC', mul_assoc, ← Real.sqrt_mul (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith [hNt.2])) hC0
  -- the sign of the conditional sum does not matter for the limit
  have hsgn : ∀ M : ℕ, ‖Colour.cE M (fun c => Complex.exp (θ * (((-1) ^ (N t + 1) * Colour.Sm q M c /
      (√(chi q) * t ^ (1 / 4 : ℝ)) : ℝ) : ℂ) * Complex.I)) -
        ((Real.exp (-(s ^ 2 * chi q * M / vel d / 2)) : ℝ) : ℂ)‖ ≤
      ε / 4 + 2 / K ^ 2 * (θ ^ 2 / vel d * (M / √t)) := fun M => by
    obtain ⟨s', hs'⟩ : ∃ s', s' = (-1) ^ (N t + 1) * s := ⟨_, rfl⟩
    have e1 : ∀ c : Fin M → Fin d, Complex.exp (θ * (((-1) ^ (N t + 1) * Colour.Sm q M c /
        (√(chi q) * t ^ (1 / 4 : ℝ)) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (Complex.I * (s' : ℂ) * (Colour.Sm q M c : ℂ)) := fun c => by
      congr 1; rw [hs', hs]; push_cast; ring
    have e2 : s' ^ 2 = s ^ 2 := by
      rw [hs', mul_pow, ← pow_mul, mul_comm (N t + 1) 2, pow_mul]; norm_num
    have e3 : |s'| = |s| := by rw [← Real.sqrt_sq_eq_abs, e2, Real.sqrt_sq_eq_abs]
    simp only [e1]
    rw [← e2]
    have hpos : 0 ≤ 2 / K ^ 2 * (θ ^ 2 / vel d * (M / √t)) := by positivity
    by_cases hle : s' ^ 2 * chi q * M / vel d ≤ K ^ 2
    · exact (hclt s' M (e3.le.trans hsδ) hle).trans (by linarith)
    · have h1 := Colour.norm_chf_le q hd2 s' M
      have h2 : ‖((Real.exp (-(s' ^ 2 * chi q * M / vel d / 2)) : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
      have h3 : 2 ≤ 2 / K ^ 2 * (θ ^ 2 / vel d * (M / √t)) := by
        rw [← hs2, ← e2, div_mul_eq_mul_div, le_div_iff₀ hK2pos]
        linarith [not_le.1 hle]
      exact (norm_sub_le _ _).trans (by linarith)
  -- first replacement: the conditional characteristic function
  have hstep1 : ‖charFun (chargeLaw q (N t) t : Measure ℝ) θ - ((pairAvg t (fun w w' : Config d (2 * N t) =>
      Real.exp (-(s ^ 2 * chi q * (tdist (stk w (N t)) (stk w' (N t))) / vel d / 2))) : ℝ) : ℂ)‖ ≤ ε / 2 := by
    have hl := pairC_cut_law (d := d) (L := 2 * N t) hd2 q (by omega : N t ≤ 2 * N t) (N t) t fun x =>
      Complex.exp (θ * ((x / (√(chi q) * t ^ (1 / 4 : ℝ)) : ℝ) : ℂ) * Complex.I)
    rw [charFun_chargeLaw, hl, ← pairC_ofReal, pairC_sub]
    refine (norm_pairC_le t _).trans ((pairAvg_mono t fun w w' => hsgn _).trans ?_)
    have e : (fun w w' : Config d (2 * N t) => ε / 4 + 2 / K ^ 2 *
        (θ ^ 2 / vel d * ((tdist (stk w (N t)) (stk w' (N t)) : ℝ) / √t))) = fun w w' => ε / 4 +
          2 / K ^ 2 * (θ ^ 2 / vel d) / √t * (tdist (stk w (N t)) (stk w' (N t)) : ℝ) := by
      funext w w'; ring
    rw [e, pairAvg_add, pairAvg_const hd0, pairAvg_mul_left]
    have h1 : 2 / K ^ 2 * (θ ^ 2 / vel d) / √t *
        pairAvg t (fun w w' : Config d (2 * N t) => (tdist (stk w (N t)) (stk w' (N t)) : ℝ)) ≤
        2 / K ^ 2 * (θ ^ 2 / vel d) / √t * (C' * √t) := mul_le_mul_of_nonneg_left hm2' (by positivity)
    have h2 : 2 / K ^ 2 * (θ ^ 2 / vel d) / √t * (C' * √t) = 2 * (θ ^ 2 / vel d * C') / K ^ 2 := by
      field_simp
    have h3 : 2 * (θ ^ 2 / vel d * C') / K ^ 2 ≤ ε / 4 := by
      rw [div_le_iff₀ hK2pos, hK2]
      have : ε / 4 * (8 * (θ ^ 2 / vel d * C' + 1) / ε) = 2 * (θ ^ 2 / vel d * C' + 1) := by field_simp; ring
      rw [this]; linarith
    linarith
  -- second replacement: the distance by the depth difference
  have hstep2 : |pairAvg t (fun w w' : Config d (2 * N t) =>
      Real.exp (-(s ^ 2 * chi q * (tdist (stk w (N t)) (stk w' (N t))) / vel d / 2))) -
      pairAvg t (fun w w' : Config d (2 * N t) => Real.exp (-(c * |depthDiff (N t) t w w'|)))| ≤ ε / 4 := by
    refine (abs_pairAvg_sub_le t _ _).trans ?_
    have h1 : ∀ w w' : Config d (2 * N t),
        |Real.exp (-(s ^ 2 * chi q * (tdist (stk w (N t)) (stk w' (N t))) / vel d / 2)) -
          Real.exp (-(c * |depthDiff (N t) t w w'|))| ≤
        c / √t * |(tdist (stk w (N t)) (stk w' (N t)) : ℝ) - (|(dep w' (N t) : ℝ) - dep w (N t)|)| := by
      intro w w'
      have e1 : s ^ 2 * chi q * (tdist (stk w (N t)) (stk w' (N t))) / vel d / 2 =
          c / √t * (tdist (stk w (N t)) (stk w' (N t)) : ℝ) := by rw [hs2, hc]; ring
      have e2 : c * |depthDiff (N t) t w w'| = c / √t * |(dep w' (N t) : ℝ) - dep w (N t)| := by
        unfold depthDiff; rw [abs_div, abs_of_pos hst]; ring
      rw [e1, e2]
      refine (Colour.abs_exp_neg_sub_exp_neg_le (by positivity) (by positivity)).trans (le_of_eq ?_)
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    refine (pairAvg_mono t h1).trans ?_
    rw [pairAvg_mul_left]
    refine (mul_le_mul_of_nonneg_left hm1 (by positivity)).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hst]
    rw [div_le_iff₀ hε] at hts
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hstep2' : ‖((pairAvg t (fun w w' : Config d (2 * N t) =>
      Real.exp (-(s ^ 2 * chi q * (tdist (stk w (N t)) (stk w' (N t))) / vel d / 2))) : ℝ) : ℂ) -
      ((pairAvg t (fun w w' : Config d (2 * N t) => Real.exp (-(c * |depthDiff (N t) t w w'|))) : ℝ) : ℂ)‖ ≤
      ε / 4 := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hstep2
  exact lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ _ _) (by linarith)

/-- **Law of the transferred charge** (cor:transfer-law). On the open chains of `2N(t)` sites, with the cut `N(t)`
between two constant multiples of `t`, the law of the charge transferred through the middle bond in the
two-measurement protocol, divided by `√χ t^{1/4}`, converges weakly to the law of `(2𝒟)^{1/4} √|G₁| G₂` with
independent standard Gaussians. -/
theorem tendsto_chargeLaw (hd : 3 ≤ d) {q : Fin d → ℝ} (hq : ∑ a, q a = 0) (hχ : 0 < chi q) {A : ℝ}
    (N : ℝ → ℕ) (hN : ∀ᶠ t in atTop, depthRate d * t ≤ N t ∧ (N t : ℝ) ≤ A * t) :
    Tendsto (fun t => chargeLaw q (N t) t) atTop (𝓝 (mixedGauss √(2 * diffCoef hd))) := by
  refine tendsto_of_seq_tendsto fun x hx => ?_
  exact ProbabilityMeasure.tendsto_of_tendsto_charFun fun θ =>
    (tendsto_charFun_charge hd hq hχ N hN θ).comp hx

/-- **Moments of the transferred charge of every even order**, with a constant that depends only on `d` and the
order. -/
theorem exists_charge_pow_le (hd : 3 ≤ d) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (q : Fin d → ℝ), ∑ a, q a = 0 → ∀ (n : ℕ) (t : ℝ), pairAvg (d := d) (L := 2 * n) t
      (fun w w' => (altSum q (stk w' n) - altSum q (stk w n)) ^ (2 * k)) ≤
        C * chi q ^ k * ((n : ℝ) + 1) ^ ((k : ℝ) / 2) := by
  have hd0 : 0 < d := by omega
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, zero_le_one, fun q hq n t => ?_⟩
    simp only [mul_zero, pow_zero, Nat.cast_zero, zero_div, Real.rpow_zero, mul_one]
    rw [pairAvg_const hd0]
  obtain ⟨C1, hC1, h1⟩ := exists_tdist_pow_le (d := d) hd k
  obtain ⟨B0, hB0⟩ : ∃ B0 : ℝ, B0 = 2 * (2 * k).factorial * Real.exp 11 * (d : ℝ) ^ k := ⟨_, rfl⟩
  have hB00 : 0 ≤ B0 := by rw [hB0]; positivity
  refine ⟨B0 * C1, by positivity, fun q hq n t => ?_⟩
  have hsum : ∑ a, q a ^ 2 = d * chi q := by unfold chi; field_simp
  have hqa : ∀ a, q a ^ 2 ≤ d * chi q := fun a => by
    rw [← hsum]; exact Finset.single_le_sum (f := fun a => q a ^ 2) (fun a _ => sq_nonneg _) (Finset.mem_univ a)
  rcases (chi_nonneg q).eq_or_lt with hχ | hχ
  · -- the zero charge
    have hq0 : q = fun _ => 0 := funext fun a => by
      have h := hqa a
      rw [← hχ, mul_zero] at h
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _))
    have h0 : ∀ v : List (Fin d), altSum q v = 0 := fun v => by
      rw [altSum_eq_range, hq0]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [lv]; cases v[i]? <;> simp
    simp only [h0, sub_zero, zero_pow (show 2 * k ≠ 0 by omega)]
    rw [pairAvg_const hd0, ← hχ, zero_pow (by omega), mul_zero, zero_mul]
  obtain ⟨B, hB⟩ : ∃ B, B = B0 * chi q ^ k := ⟨_, rfl⟩
  have hB0' : 0 ≤ B := by rw [hB]; positivity
  have hBe : B0 * C1 * chi q ^ k =
      B * C1 := by rw [hB]; ring
  rw [hBe]
  have hQ : 0 < √(d * chi q) := Real.sqrt_pos.2 (by positivity)
  rw [pairAvg_cut_law (by omega) q (by omega : n ≤ 2 * n) n t fun x => x ^ (2 * k)]
  have h2 : ∀ w w' : Config d (2 * n), Colour.cER (tdist (stk w n) (stk w' n))
      (fun c => ((-1) ^ (n + 1) * Colour.Sm q _ c) ^ (2 * k)) ≤
        B * ((tdist (stk w n) (stk w' n) : ℝ) + 1) ^ k := fun w w' => by
    have h3 := Colour.cER_pow_le hd q hq hQ (fun a => Real.abs_le_sqrt (hqa a)) k (tdist (stk w n) (stk w' n))
    have e : ∀ x : ℝ, ((-1) ^ (n + 1) * x) ^ (2 * k) = x ^ (2 * k) := fun x => by
      rw [mul_pow, ← pow_mul, show (n + 1) * (2 * k) = 2 * ((n + 1) * k) by ring, pow_mul]; norm_num
    simp only [e]
    refine h3.trans (le_of_eq ?_)
    rw [hB, hB0, pow_mul (√_), Real.sq_sqrt (by positivity), mul_pow]; ring
  refine (pairAvg_mono t h2).trans ?_
  rw [pairAvg_mul_left, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hB0'
  exact h1 n t

/-- **Moments of the transferred charge** (cor:transfer-law): for every `s > 0`,
`E|𝒥_t|^s / (χ^{s/2} t^{s/4}) → (2𝒟)^{s/4} E|G₁|^{s/2} E|G₂|^s`. -/
theorem tendsto_charge_moment (hd : 3 ≤ d) {q : Fin d → ℝ} (hq : ∑ a, q a = 0) (hχ : 0 < chi q) {A : ℝ}
    (N : ℝ → ℕ) (hN : ∀ᶠ t in atTop, depthRate d * t ≤ N t ∧ (N t : ℝ) ≤ A * t) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun t => pairAvg t (fun w w' : Config d (2 * N t) =>
        |altSum q (stk w' (N t)) - altSum q (stk w (N t))| ^ s) / (chi q ^ (s / 2) * t ^ (s / 4))) atTop
      (𝓝 ((2 * diffCoef hd) ^ (s / 4) * ((∫ x, |x| ^ (s / 2) ∂(gaussianReal 0 1)) *
        ∫ x, |x| ^ s ∂(gaussianReal 0 1)))) := by
  have hd0 : 0 < d := by omega
  have hA : 0 ≤ A := by
    obtain ⟨t, ht, ht1⟩ := (hN.and (eventually_gt_atTop (0 : ℝ))).exists
    have h1 := (mul_pos (depthRate_pos (d := d)) ht1).le.trans (ht.1.trans ht.2)
    exact nonneg_of_mul_nonneg_left h1 ht1
  have hDf : 0 ≤ 2 * diffCoef hd := by
    unfold diffCoef; have := dB_nonneg hd; positivity
  have h := tendsto_scaled_moment (ρ := fun t => cutLaw q (2 * N t) (N t) t) hχ (Real.sqrt_nonneg _)
    (tendsto_chargeLaw hd hq hχ N hN) (fun k => ?_) hs
  · have e : √(2 * diffCoef hd) ^ (s / 2) = (2 * diffCoef hd) ^ (s / 4) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hDf]; congr 1; ring
    rw [e] at h
    refine h.congr fun t => ?_
    rw [cutLaw, ProbabilityMeasure.coe_mk, integral_pairLaw t _ (by fun_prop : Measurable fun x : ℝ => |x| ^ s)]
    rfl
  · obtain ⟨C', hC0', hC'⟩ := exists_charge_pow_le (d := d) hd k
    obtain ⟨C, hCe⟩ : ∃ C, C = C' * chi q ^ k := ⟨_, rfl⟩
    have hC0 : 0 ≤ C := by rw [hCe]; positivity
    have hC := hC' q hq
    rw [← hCe] at hC
    refine ⟨C * (A + 1) ^ ((k : ℝ) / 2), ?_⟩
    filter_upwards [hN, eventually_ge_atTop (1 : ℝ)] with t hNt ht1
    have ht0 : 0 < t := by linarith
    refine ⟨integrable_pairLaw t _ (by fun_prop : Continuous fun x : ℝ => x ^ (2 * k)).stronglyMeasurable, ?_⟩
    rw [cutLaw, ProbabilityMeasure.coe_mk, integral_pairLaw t _ (by fun_prop : Measurable fun x : ℝ => x ^ (2 * k))]
    refine (hC (N t) t).trans ?_
    rw [mul_assoc, ← Real.mul_rpow (by positivity) ht0.le]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by linarith [hNt.2]) (by positivity)) hC0

/-- **thm:singlet-transfer, the upper bound for every order**: `E|𝒥|^s ≤ C_s χ^{s/2} (n + 1)^{s/4}` for every `s > 0`,
every charge, time and length of the chain. -/
theorem singlet_transfer_upper (hd : 3 ≤ d) {s : ℝ} (hs : 0 < s) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (q : Fin d → ℝ), ∑ a, q a = 0 → ∀ (n : ℕ) (t : ℝ),
      pairAvg (d := d) (L := 2 * n) t (fun w w' => |xfer q n w w'| ^ s) ≤
        C * chi q ^ (s / 2) * ((n : ℝ) + 1) ^ (s / 4) := by
  obtain ⟨k, hk⟩ := exists_nat_gt s
  have hk0 : (0 : ℝ) < k := hs.trans hk
  obtain ⟨C, hC0, hC⟩ := exists_charge_pow_le (d := d) hd k
  refine ⟨C ^ (s / (2 * k)), by positivity, fun q hq n t => ?_⟩
  have hχ := chi_nonneg q
  have h1 := pairAvg_rpow_le (d := d) (L := 2 * n) (by omega) t (xfer q n) hs
    (show s ≤ ((2 * k : ℕ) : ℝ) by push_cast; linarith)
  refine h1.trans ?_
  have h2 : pairAvg (d := d) (L := 2 * n) t (fun w w' => |xfer q n w w'| ^ ((2 * k : ℕ) : ℝ)) ≤
      C * chi q ^ k * ((n : ℝ) + 1) ^ ((k : ℝ) / 2) := by
    refine le_trans (le_of_eq ?_) (hC q hq n t)
    congr 1; funext w w'
    rw [Real.rpow_natCast, pow_mul, sq_abs, ← pow_mul]
    rfl
  have h3 : 0 ≤ pairAvg (d := d) (L := 2 * n) t (fun w w' => |xfer q n w w'| ^ ((2 * k : ℕ) : ℝ)) :=
    pairAvg_nonneg (by omega) t fun w w' => by positivity
  refine (Real.rpow_le_rpow h3 h2 (by positivity)).trans (le_of_eq ?_)
  have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hC0 (by positivity), ← Real.rpow_natCast (chi q),
    ← Real.rpow_mul hχ, ← Real.rpow_mul hn]
  push_cast
  congr 2
  · congr 1; field_simp
  · field_simp; norm_num

/-- **thm:singlet-transfer, the moments of every order**: on the chain of `2n` sites, `n = ⌈200d²(1+|t|)⌉`, and for
`|t| ≥ t₀`, `E|𝒥|^s` is between two multiples of `χ^{s/2}|t|^{s/4}` that depend only on `s` and `d`. -/
theorem singlet_transfer_moments (hd : 3 ≤ d) : ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ s : ℝ, 0 < s → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ q : Fin d → ℝ, ∑ a, q a = 0 → ∀ t : ℝ, t₀ ≤ |t| → ∀ n : ℕ, n = ⌈200 * (d : ℝ) ^ 2 * (1 + |t|)⌉₊ →
      c * (chi q ^ (s / 2) * |t| ^ (s / 4)) ≤ pairAvg (d := d) (L := 2 * n) t (fun w w' => |xfer q n w w'| ^ s) ∧
      pairAvg (d := d) (L := 2 * n) t (fun w w' => |xfer q n w w'| ^ s) ≤ C * (chi q ^ (s / 2) * |t| ^ (s / 4)) := by
  obtain ⟨c, _, δ, t₀, hc, _, hδ, ht₀, h⟩ := singlet_transfer_rpow (d := d) hd
  refine ⟨max 1 t₀, by positivity, fun s hs => ?_⟩
  obtain ⟨C, hC0, hC⟩ := singlet_transfer_upper (d := d) hd hs
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 400 * (d : ℝ) ^ 2 + 2 := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  refine ⟨δ * c ^ (s / 2), C * K ^ (s / 4) + 1, by positivity, by positivity, fun q hq t ht n hn => ⟨?_, ?_⟩⟩
  · have h1 := (h q hq t ((le_max_right _ _).trans ht) n hn s hs).1
    refine le_trans (le_of_eq ?_) h1
    rw [Real.mul_rpow hc.le (by have := chi_nonneg q; positivity), Real.mul_rpow (chi_nonneg q) (Real.sqrt_nonneg _),
      Real.sqrt_eq_rpow, ← Real.rpow_mul (abs_nonneg t), show 1 / 2 * (s / 2) = s / 4 by ring]
    ring
  · have ht1 : 1 ≤ |t| := (le_max_left _ _).trans ht
    have h1 := hC q hq n t
    have h2 : (n : ℝ) + 1 ≤ K * |t| := by
      have h3 : (n : ℝ) < 200 * (d : ℝ) ^ 2 * (1 + |t|) + 1 := by rw [hn]; exact Nat.ceil_lt_add_one (by positivity)
      have h4 : 0 ≤ (d : ℝ) ^ 2 := by positivity
      rw [hK]; nlinarith
    have h5 : ((n : ℝ) + 1) ^ (s / 4) ≤ K ^ (s / 4) * |t| ^ (s / 4) := by
      rw [← Real.mul_rpow hK0.le (abs_nonneg t)]
      exact Real.rpow_le_rpow (by positivity) h2 (by positivity)
    have h6 : 0 ≤ chi q ^ (s / 2) := Real.rpow_nonneg (chi_nonneg q) _
    have h7 : 0 ≤ chi q ^ (s / 2) * |t| ^ (s / 4) := by positivity
    calc _ ≤ C * chi q ^ (s / 2) * ((n : ℝ) + 1) ^ (s / 4) := h1
      _ ≤ C * chi q ^ (s / 2) * (K ^ (s / 4) * |t| ^ (s / 4)) := by gcongr
      _ = C * K ^ (s / 4) * (chi q ^ (s / 2) * |t| ^ (s / 4)) := by ring
      _ ≤ _ := by linarith

end Transfer

end Kpz.Singlet
