import Kpz.Noise.Fourier
import Kpz.Noise.CauchyChar

/-! The diffusive limit of the infinite-volume wave correlation (thm:noise-diffusion (ii)): `F_∞(εp, τ₀/ε²) → e^{-𝒟p²τ₀}` as `ε ↓ 0`, for `p ≠ 0` (`tendsto_infF`).

The manuscript passes the resolvent identity to `F_∞` and repeats the argument of (i). Here the
Cauchy limit (i) itself is used, on the rings, through its uniformity in the ring length
(`Kpz.Noise.noiseCauchyLimit`): writing `F_L(k, t) = ∫ cos((ω/𝒟κ²) 𝒟κ²t) dμ_{L,k}(ω)`,

* the Cauchy limit applied to `y ↦ cos(y s₀)` and the characteristic function
  `∫ cos(y s₀) dy / (π(1+y²)) = e^{-s₀}` give `∫ cos((ω/𝒟κ²) s₀) dμ ≈ e^{-s₀}`;
* `|cos(y s) - cos(y s₀)| ≤ min(2, δ|y|)` when `|s - s₀| ≤ δ`, and the Cauchy limit applied to
  `y ↦ min(2, δ|y|)` bounds the error by the small Cauchy integral of that function.

This gives `|F_L(k, t) - e^{-s₀}| ≤ 3η` for every ring with `κ` small and `|𝒟κ²t - s₀| ≤ δ`
(`norm_corrF_sub_exp_le`), and the bound passes to `F_∞` through `F_L(k_L, t) → F_∞(k, t)`, since
`𝒟κ(εp)² τ₀/ε² → 𝒟p²τ₀`. -/

noncomputable section
open Matrix Finset Filter Topology MeasureTheory Real

namespace Kpz.Noise

variable {d : ℕ}

/-! ### The modulus `κ = |1 - e^{ik}|` -/

theorem kappa_sq (k : ℝ) : kappa k ^ 2 = 2 - 2 * Real.cos k := by
  unfold kappa
  rw [Complex.sq_norm, Complex.normSq_apply]
  have e : Complex.I * (k : ℂ) = (k : ℂ) * Complex.I := mul_comm _ _
  simp only [e, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  nlinarith [Real.sin_sq_add_cos_sq k]

theorem abs_kappa_sq_sub_le {k : ℝ} (hk : |k| ≤ 1) : |kappa k ^ 2 - k ^ 2| ≤ 5 / 48 * k ^ 4 := by
  rw [kappa_sq]
  have h := Real.cos_bound hk
  have e : 2 - 2 * Real.cos k - k ^ 2 = -2 * (Real.cos k - (1 - k ^ 2 / 2)) := by ring
  rw [e, abs_mul, abs_neg, abs_two, Even.pow_abs (by decide)] at *
  linarith

theorem continuous_kappa : Continuous kappa := by
  unfold kappa; fun_prop

theorem kappa_zero : kappa 0 = 0 := by
  simp [kappa]

theorem kappa_nonneg (k : ℝ) : 0 ≤ kappa k := norm_nonneg _

theorem kappa_waveNumber_of_dvd {L : ℕ} (hL : L ≠ 0) {n : ℤ} (h : (L : ℤ) ∣ n) :
    kappa (waveNumber L n) = 0 := by
  obtain ⟨m, rfl⟩ := h
  have hL' : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hL
  have e : Complex.I * ((waveNumber L (L * m) : ℝ) : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
    unfold waveNumber
    push_cast
    field_simp
  unfold kappa
  rw [e, Complex.exp_int_mul_two_pi_mul_I, sub_self, norm_zero]

theorem diffusionConstant_pos {J r : ℝ} (hr : 0 < r) : 0 < diffusionConstant J r := by
  unfold diffusionConstant
  positivity

/-! ### The estimate on the rings -/

/-- **The wave correlation on the rings is close to `e^{-s₀}`** when `κ` is small and `𝒟κ²t` is
close to `s₀`, uniformly in the ring length, the number of colours and the charge. -/
theorem norm_corrF_sub_exp_le (J r : ℝ) (hr : 0 < r) {s₀ : ℝ} (hs₀ : 0 < s₀) {η : ℝ}
    (hη : 0 < η) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∃ δ : ℝ, 0 < δ ∧ δ < s₀ ∧
      ∀ (d L : ℕ) (q : Matrix (Fin d) (Fin d) ℂ), qᴴ = q → q ≠ 0 → trace q = 0 →
      ∀ n : ℤ, ¬ (L : ℤ) ∣ n → 2 * ⌊1 / kappa (waveNumber L n)⌋₊ + 2 < L →
      kappa (waveNumber L n) < κ₀ → ∀ t : ℝ, 0 ≤ t →
      |diffusionConstant J r * kappa (waveNumber L n) ^ 2 * t - s₀| ≤ δ →
      ‖corrF L q J r (waveNumber L n) t - ((Real.exp (-s₀) : ℝ) : ℂ)‖ ≤ 3 * η := by
  obtain ⟨δ, hδη, hδ⟩ := ((tendsto_cauchyInt_tailFn.eventually (gt_mem_nhds hη)).and
    (Ioo_mem_nhdsGT hs₀)).exists
  obtain ⟨κ₁, hκ₁, h₁⟩ := noiseCauchyLimit J r hr (fun y => Real.cos (y * s₀)) (by fun_prop)
    ⟨1, fun y => Real.abs_cos_le_one _⟩ η hη
  obtain ⟨κ₂, hκ₂, h₂⟩ := noiseCauchyLimit J r hr (tailFn δ) (continuous_tailFn δ)
    ⟨2, abs_tailFn_le hδ.1.le⟩ η hη
  refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, δ, hδ.1, hδ.2, ?_⟩
  intro d L q hq hq0 hqt n hn hR hκ t ht hs
  have hL : 0 < L := by omega
  obtain ⟨_, _, _, _, μ, hμ, hsym, hcos, _⟩ := noisePD d L q hq hq0 hqt hL J r hr n
  have e1 := h₁ d L q hq hq0 hqt n hn hR (hκ.trans_le (min_le_left _ _)) μ hμ hsym hcos
  have e2 := h₂ d L q hq hq0 hqt n hn hR (hκ.trans_le (min_le_right _ _)) μ hμ hsym hcos
  set c := diffusionConstant J r * kappa (waveNumber L n) ^ 2 with hc
  have hct : 0 < c * t := by
    have := (abs_le.1 hs).1
    linarith [hδ.2]
  have hc0 : c ≠ 0 := by
    rintro h
    rw [h, zero_mul] at hct
    exact lt_irrefl _ hct
  have h3 : cauchyInt (fun y => Real.cos (y * s₀)) = Real.exp (-s₀) := by
    rw [cauchyInt_cos, abs_of_pos hs₀]
  have hint1 : Integrable (fun ω : ℝ => Real.cos (ω * t)) μ :=
    integrable_of_cont_bdd (by fun_prop) (fun _ => Real.abs_cos_le_one _)
  have hint2 : Integrable (fun ω : ℝ => Real.cos (ω / c * s₀)) μ :=
    integrable_of_cont_bdd (by fun_prop) (fun _ => Real.abs_cos_le_one _)
  have hint3 : Integrable (fun ω : ℝ => tailFn δ (ω / c)) μ :=
    integrable_of_cont_bdd ((continuous_tailFn δ).comp (by fun_prop))
      (fun _ => abs_tailFn_le hδ.1.le _)
  have h5 : |∫ ω, Real.cos (ω * t) ∂μ - ∫ ω, Real.cos (ω / c * s₀) ∂μ| ≤
      ∫ ω, tailFn δ (ω / c) ∂μ := by
    rw [← integral_sub hint1 hint2]
    refine abs_integral_le_integral_abs.trans
      (integral_mono (hint1.sub hint2).abs hint3 fun ω => ?_)
    have h := abs_cos_sub_cos_le_tailFn (a := c * t) (b := s₀) (ω / c) hs
    rwa [show ω / c * (c * t) = ω * t by field_simp] at h
  rw [hcos t ht, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  unfold cauchyInt at h3 hδη
  rw [h3] at e1
  calc |∫ ω, Real.cos (ω * t) ∂μ - Real.exp (-s₀)|
      ≤ |∫ ω, Real.cos (ω * t) ∂μ - ∫ ω, Real.cos (ω / c * s₀) ∂μ| +
          |∫ ω, Real.cos (ω / c * s₀) ∂μ - Real.exp (-s₀)| := abs_sub_le _ _ _
    _ ≤ ∫ ω, tailFn δ (ω / c) ∂μ + η := add_le_add h5 e1.le
    _ ≤ 3 * η := by
        have := (abs_lt.1 e2).2
        linarith

/-! ### The diffusive limit of `F_∞` -/

theorem tendsto_kappa_mul_zero (p : ℝ) :
    Tendsto (fun ε : ℝ => kappa (ε * p)) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds ?_
  have hc : Continuous fun ε : ℝ => kappa (ε * p) :=
    continuous_kappa.comp (by fun_prop : Continuous fun ε : ℝ => ε * p)
  simpa [kappa_zero] using hc.tendsto 0

theorem tendsto_rescaled_kappa (J r p τ₀ : ℝ) :
    Tendsto (fun ε : ℝ => diffusionConstant J r * kappa (ε * p) ^ 2 * (τ₀ / ε ^ 2)) (𝓝[>] 0)
      (𝓝 (diffusionConstant J r * p ^ 2 * τ₀)) := by
  set D := diffusionConstant J r
  rw [tendsto_iff_dist_tendsto_zero]
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |ε * p| ≤ 1 := by
    have hc : Continuous fun ε : ℝ => |ε * p| := by fun_prop
    have H : Tendsto (fun ε : ℝ => |ε * p|) (𝓝 0) (𝓝 0) := by simpa using hc.tendsto 0
    exact ((tendsto_nhdsWithin_of_tendsto_nhds H).eventually_lt_const one_pos).mono
      fun _ h => h.le
  have hbd : Tendsto (fun ε : ℝ => |D| * |τ₀| * (5 / 48) * p ^ 4 * ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have hc : Continuous fun ε : ℝ => |D| * |τ₀| * (5 / 48) * p ^ 4 * ε ^ 2 := by fun_prop
    simpa using hc.tendsto 0
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hbd
  filter_upwards [hsmall, self_mem_nhdsWithin] with ε h1 h2
  have hε : 0 < ε := h2
  rw [Real.dist_eq]
  have e : D * kappa (ε * p) ^ 2 * (τ₀ / ε ^ 2) - D * p ^ 2 * τ₀ =
      D * τ₀ / ε ^ 2 * (kappa (ε * p) ^ 2 - (ε * p) ^ 2) := by
    field_simp
  rw [e, abs_mul, abs_div, abs_mul, abs_of_pos (by positivity : 0 < ε ^ 2)]
  calc |D| * |τ₀| / ε ^ 2 * |kappa (ε * p) ^ 2 - (ε * p) ^ 2|
      ≤ |D| * |τ₀| / ε ^ 2 * (5 / 48 * (ε * p) ^ 4) := by
        gcongr
        exact abs_kappa_sq_sub_le h1
    _ = |D| * |τ₀| * (5 / 48) * p ^ 4 * ε ^ 2 := by
        field_simp

/-- **`F_∞(εp, τ₀/ε²) → e^{-𝒟p²τ₀}`** as `ε ↓ 0`, for `p ≠ 0` (thm:noise-diffusion (ii)). -/
theorem tendsto_infF {q : Matrix (Fin d) (Fin d) ℂ} (hq : qᴴ = q) (hq0 : q ≠ 0)
    (hqt : trace q = 0) {J r : ℝ} (hr : 0 < r) {p : ℝ} (hp : p ≠ 0) {τ₀ : ℝ} (hτ : 0 < τ₀) :
    Tendsto (fun ε : ℝ => infF d q J r (ε * p) (τ₀ / ε ^ 2)) (𝓝[>] 0)
      (𝓝 ((Real.exp (-(diffusionConstant J r * p ^ 2 * τ₀)) : ℝ) : ℂ)) := by
  set D := diffusionConstant J r with hDdef
  have hD : 0 < D := diffusionConstant_pos hr
  set s₀ := D * p ^ 2 * τ₀ with hs₀def
  have hs₀ : 0 < s₀ := by positivity
  rw [Metric.tendsto_nhds]
  intro η' hη'
  obtain ⟨κ₀, hκ₀, δ, hδ, hδs, hest⟩ := norm_corrF_sub_exp_le J r hr hs₀ (η := η' / 4) (by positivity)
  have hA := (tendsto_kappa_mul_zero p).eventually_lt_const hκ₀
  have hB := (tendsto_rescaled_kappa J r p τ₀).eventually (Metric.ball_mem_nhds _ (half_pos hδ))
  filter_upwards [hA, hB, self_mem_nhdsWithin] with ε h1 h2 h3
  have hε : 0 < ε := h3
  set k := ε * p with hk
  set t := τ₀ / ε ^ 2 with ht
  have ht0 : 0 ≤ t := by positivity
  simp only [Real.dist_eq] at h2
  have hκpos : 0 < kappa k := by
    rcases (kappa_nonneg k).lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h] at h2
      have := (abs_lt.1 h2).1
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        zero_mul, zero_sub] at this
      linarith
  -- the approximating rings
  set n := nSeq k with hn
  have hkL := tendsto_waveNumber_nSeq k
  have hlim := tendsto_corrF_infF (J := J) hq hq0 hqt hr ht0 hkL
  have hκL : Tendsto (fun L : ℕ => kappa (waveNumber L (n L))) atTop (𝓝 (kappa k)) :=
    (continuous_kappa.tendsto k).comp hkL
  have hsL : Tendsto (fun L : ℕ => D * kappa (waveNumber L (n L)) ^ 2 * t) atTop
      (𝓝 (D * kappa k ^ 2 * t)) :=
    ((hκL.pow 2).const_mul D).mul_const t
  have hev : ∀ᶠ L : ℕ in atTop,
      ‖corrF L q J r (waveNumber L (n L)) t - ((Real.exp (-s₀) : ℝ) : ℂ)‖ ≤ 3 * (η' / 4) := by
    have e1 := hκL.eventually_lt_const h1
    have e2 := hκL.eventually_const_lt (half_lt_self hκpos)
    have e3 := hsL.eventually (Metric.ball_mem_nhds _ (half_pos hδ))
    have e4 := eventually_gt_atTop (⌈4 / kappa k⌉₊ + 2)
    filter_upwards [e1, e2, e3, e4] with L hL1 hL2 hL3 hL4
    simp only [Real.dist_eq] at hL3
    have hLpos : L ≠ 0 := by omega
    refine hest d L q hq hq0 hqt (n L) (fun hdvd => ?_) ?_ hL1 t ht0 ?_
    · rw [kappa_waveNumber_of_dvd hLpos hdvd] at hL2
      linarith
    · have hpos : 0 < kappa (waveNumber L (n L)) := (half_pos hκpos).trans hL2
      have hfl : (⌊1 / kappa (waveNumber L (n L))⌋₊ : ℝ) ≤ 2 / kappa k := by
        refine (Nat.floor_le (by positivity)).trans ?_
        rw [div_le_div_iff₀ hpos hκpos]
        linarith
      have hce : 4 / kappa k ≤ (⌈4 / kappa k⌉₊ : ℝ) := Nat.le_ceil _
      have : ((2 * ⌊1 / kappa (waveNumber L (n L))⌋₊ + 2 : ℕ) : ℝ) < (L : ℝ) := by
        have hL4' : ((⌈4 / kappa k⌉₊ + 2 : ℕ) : ℝ) < L := by exact_mod_cast hL4
        push_cast at hL4' ⊢
        have h24 : 2 * (2 / kappa k) = 4 / kappa k := by ring
        linarith
      exact_mod_cast this
    · calc |D * kappa (waveNumber L (n L)) ^ 2 * t - s₀|
          ≤ |D * kappa (waveNumber L (n L)) ^ 2 * t - D * kappa k ^ 2 * t| +
              |D * kappa k ^ 2 * t - s₀| := abs_sub_le _ _ _
        _ ≤ δ / 2 + δ / 2 := add_le_add hL3.le h2.le
        _ = δ := by ring
  have hfin := le_of_tendsto (hlim.sub_const (((Real.exp (-s₀) : ℝ) : ℂ))).norm hev
  rw [dist_eq_norm]
  linarith

end Kpz.Noise
