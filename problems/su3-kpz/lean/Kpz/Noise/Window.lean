import Kpz.Noise.Main
import Kpz.Noise.Cauchy

/-! Every ring of at least three sites satisfies the window condition of thm:noise-diffusion.

The statements `NoiseDiffusion`, `NoiseDiffusionLimit` and `NoiseCauchyLimit` assume
`2⌊1/κ⌋ + 2 < L` for the wave number `k = 2πn/L`, `L ∤ n`, where `κ = |1 - e^{ik}|`. This holds
on every ring of `L ≥ 3` sites (proof of thm:noise-diffusion): `κ = 2|sin(k/2)| = 2|sin(πn/L)|`, and `πn/L` lies at
distance at least `π/L` from `πℤ`, so Jordan's inequality `sin x ≥ 2x/π` on `[0, π/2]` (strict
on `(0, π/2)`) gives `κ > 4/L`. Hence `⌊1/κ⌋ < L/4`, and `2⌊1/κ⌋ + 2 < L` follows for `L ≥ 3`.

* `window_of_three_le`: the window condition for `L ≥ 3` and `L ∤ n`.
* `noiseDiffusion_of_three_le`, `noiseDiffusionLimit_of_three_le`,
  `noiseCauchyLimit_of_three_le`: the three statements with the window condition replaced by
  `3 ≤ L`. -/

noncomputable section
open Matrix Real

namespace Kpz.Noise

/-- `κ = |1 - e^{ik}| = 2|sin(k/2)|`. -/
theorem kappa_eq_two_abs_sin (k : ℝ) : kappa k = 2 * |Real.sin (k / 2)| := by
  have h0 : 0 ≤ 2 * |Real.sin (k / 2)| := by positivity
  rw [kappa, ← Real.sqrt_sq h0, ← Real.sqrt_sq (norm_nonneg _)]
  congr 1
  have hexp : Complex.exp (Complex.I * k) = (Real.cos k : ℂ) + (Real.sin k : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [Complex.sq_norm, hexp, Complex.normSq_apply, mul_pow, sq_abs]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.one_re,
    Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im]
  have hc := Real.cos_two_mul (k / 2)
  rw [show 2 * (k / 2) = k by ring] at hc
  have hs := Real.sin_sq_add_cos_sq (k / 2)
  have hk := Real.sin_sq_add_cos_sq k
  linear_combination hk - 4 * hs - 2 * hc

/-- Jordan's inequality at `x = πa/L`: `sin(πa/L) > 2/L` for `1 ≤ a` and `2a ≤ L`, if `L > 2`. -/
theorem two_div_lt_sin {L a : ℝ} (hL : 2 < L) (ha : 1 ≤ a) (haL : 2 * a ≤ L) :
    2 / L < Real.sin (π * a / L) := by
  have hL0 : 0 < L := by linarith
  rcases haL.lt_or_eq with hlt | heq
  · have hx0 : 0 < π * a / L := by positivity
    have hx1 : π * a / L < π / 2 := by
      rw [div_lt_div_iff₀ hL0 two_pos]; nlinarith [Real.pi_pos]
    have hJ := Real.mul_lt_sin hx0 hx1
    have he : 2 / π * (π * a / L) = 2 * a / L := by field_simp
    rw [he] at hJ
    have : 2 / L ≤ 2 * a / L := div_le_div_of_nonneg_right (by linarith) hL0.le
    linarith
  · have hx : π * a / L = π / 2 := by rw [← heq]; field_simp
    rw [hx, Real.sin_pi_div_two, div_lt_one hL0]
    exact hL

/-- `κ > 4/L` for the wave number `k = 2πn/L` with `L ∤ n`, on a ring of `L ≥ 3` sites. -/
theorem four_div_lt_kappa {L : ℕ} {n : ℤ} (hL : 3 ≤ L) (hn : ¬ (L : ℤ) ∣ n) :
    4 / (L : ℝ) < kappa (waveNumber L n) := by
  have hLz : (0 : ℤ) < L := by exact_mod_cast (show 0 < L by omega)
  have hLr : (2 : ℝ) < L := by exact_mod_cast (show 2 < L by omega)
  have hL0 : (0 : ℝ) < L := by linarith
  set r : ℤ := n % L with hr
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hLz.ne'
  have hrL : r < L := Int.emod_lt_of_pos _ hLz
  have hr1 : r ≠ 0 := fun h => hn (Int.dvd_iff_emod_eq_zero.2 h)
  have hnr : n = L * (n / L) + r := (Int.mul_ediv_add_emod n L).symm
  -- `k/2 = πr/L + (n/L)π`
  have hk : waveNumber L n / 2 = π * (r : ℝ) / L + ((n / L : ℤ) : ℝ) * π := by
    rw [waveNumber]
    conv_lhs => rw [hnr]
    push_cast
    field_simp
    ring
  have hsin : |Real.sin (waveNumber L n / 2)| = |Real.sin (π * (r : ℝ) / L)| := by
    rw [hk, Real.sin_add_int_mul_pi, abs_mul, abs_neg_one_zpow, one_mul]
  rw [kappa_eq_two_abs_sin, hsin]
  have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hrL' : (r : ℝ) < L := by exact_mod_cast hrL
  -- `sin(πr/L) > 2/L`, by Jordan's inequality at `r` or at `L - r`
  have hmain : 2 / (L : ℝ) < Real.sin (π * (r : ℝ) / L) := by
    rcases le_or_gt (2 * (r : ℝ)) L with h | h
    · exact two_div_lt_sin hLr hr1' h
    · have hsym : Real.sin (π * (r : ℝ) / L) = Real.sin (π * ((L : ℝ) - r) / L) := by
        rw [show π * ((L : ℝ) - r) / L = π - π * (r : ℝ) / L by field_simp, Real.sin_pi_sub]
      have hLr1 : (1 : ℝ) ≤ (L : ℝ) - r := by
        have : r + 1 ≤ (L : ℤ) := hrL
        have : (r : ℝ) + 1 ≤ ((L : ℤ) : ℝ) := by exact_mod_cast this
        push_cast at this; linarith
      rw [hsym]
      exact two_div_lt_sin hLr hLr1 (by linarith)
  have hpos : 0 < Real.sin (π * (r : ℝ) / L) := lt_trans (by positivity) hmain
  rw [abs_of_pos hpos]
  have : 4 / (L : ℝ) = 2 * (2 / L) := by ring
  linarith

/-- **The window condition holds on every ring of at least three sites** (thm:noise-diffusion; the remark at the end of its proof). For `L ≥ 3` and a wave number `k = 2πn/L` with `L ∤ n`,
`κ = |1 - e^{ik}|` satisfies `2⌊1/κ⌋ + 2 < L`. -/
theorem window_of_three_le {L : ℕ} {n : ℤ} (hL : 3 ≤ L) (hn : ¬ (L : ℤ) ∣ n) :
    2 * ⌊1 / kappa (waveNumber L n)⌋₊ + 2 < L := by
  have hκ := four_div_lt_kappa hL hn
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have h4 : (0 : ℝ) < 4 / L := by positivity
  have hinv : 1 / kappa (waveNumber L n) < L / 4 := by
    have := one_div_lt_one_div_of_lt h4 hκ
    rwa [one_div_div] at this
  have hfl : (⌊1 / kappa (waveNumber L n)⌋₊ : ℝ) ≤ 1 / kappa (waveNumber L n) :=
    Nat.floor_le (one_div_pos.2 (h4.trans hκ)).le
  have h : ((4 * ⌊1 / kappa (waveNumber L n)⌋₊ : ℕ) : ℝ) < L := by
    push_cast; linarith
  have h' : 4 * ⌊1 / kappa (waveNumber L n)⌋₊ < L := by exact_mod_cast h
  omega

/-- **Gaussian diffusion with `𝒟 = r + J²/r`: the resolvent identity** (thm:noise-diffusion), on every ring of `L ≥ 3` sites. This is `NoiseDiffusion` with the window condition
`2⌊1/κ⌋ + 2 < L` replaced by `3 ≤ L`, using `window_of_three_le`. -/
theorem noiseDiffusion_of_three_le :
    ∃ C : ℝ, ∀ (d L : ℕ) (q : Matrix (Fin d) (Fin d) ℂ), qᴴ = q → q ≠ 0 → trace q = 0 →
      ∀ J r : ℝ, 0 < r → ∀ n : ℤ, ¬ (L : ℤ) ∣ n → 3 ≤ L → ∀ s : ℝ, 0 < s →
        Function.Bijective (fun Y : Op d L =>
          ((s * diffusionConstant J r * kappa (waveNumber L n) ^ 2 : ℝ) : ℂ) • Y
            - generator J r Y) ∧
        ∀ Y : Op d L,
          ((s * diffusionConstant J r * kappa (waveNumber L n) ^ 2 : ℝ) : ℂ) • Y
            - generator J r Y = wave L q (waveNumber L n) →
          ∃ Δ : ℝ,
            ((diffusionConstant J r * kappa (waveNumber L n) ^ 2 : ℝ) : ℂ) *
              ip (wave L q (waveNumber L n)) Y = ((1 / (1 + s - Δ) : ℝ) : ℂ) ∧
            0 ≤ Δ ∧
            Δ ≤ min ((J / r) ^ 2 / (1 + (J / r) ^ 2))
              (C * (1 + s) * (J / r) ^ 2 * kappa (waveNumber L n)) := by
  obtain ⟨C, hC⟩ := noiseDiffusion
  exact ⟨C, fun d L q hq hq0 hqt J r hr n hn hL s hs =>
    hC d L q hq hq0 hqt J r hr n hn (window_of_three_le hL hn) s hs⟩

/-- **The diffusive limit of the resolvent** (thm:noise-diffusion), on every ring of
`L ≥ 3` sites. This is `NoiseDiffusionLimit` with the window condition `2⌊1/κ⌋ + 2 < L`
replaced by `3 ≤ L`, using `window_of_three_le`. -/
theorem noiseDiffusionLimit_of_three_le :
    ∀ J r : ℝ, 0 < r → ∀ ε : ℝ, 0 < ε → ∃ κ₀ : ℝ, 0 < κ₀ ∧
      ∀ (d L : ℕ) (q : Matrix (Fin d) (Fin d) ℂ), qᴴ = q → q ≠ 0 → trace q = 0 →
      ∀ n : ℤ, ¬ (L : ℤ) ∣ n → 3 ≤ L →
        kappa (waveNumber L n) < κ₀ → ∀ s : ℝ, 0 < s → ∀ Y : Op d L,
          ((s * diffusionConstant J r * kappa (waveNumber L n) ^ 2 : ℝ) : ℂ) • Y
            - generator J r Y = wave L q (waveNumber L n) →
          ‖((diffusionConstant J r * kappa (waveNumber L n) ^ 2 : ℝ) : ℂ) *
              ip (wave L q (waveNumber L n)) Y - ((1 / (1 + s) : ℝ) : ℂ)‖ < ε := by
  intro J r hr ε hε
  obtain ⟨κ₀, hκ₀, h⟩ := noiseDiffusionLimit J r hr ε hε
  exact ⟨κ₀, hκ₀, fun d L q hq hq0 hqt n hn hL =>
    h d L q hq hq0 hqt n hn (window_of_three_le hL hn)⟩

/-- **The rescaled frequency law tends to the Cauchy law** (thm:noise-diffusion,
part (i)), on every ring of `L ≥ 3` sites. This is `NoiseCauchyLimit` with the window condition
`2⌊1/κ⌋ + 2 < L` replaced by `3 ≤ L`, using `window_of_three_le`. -/
theorem noiseCauchyLimit_of_three_le :
    ∀ J r : ℝ, 0 < r → ∀ f : ℝ → ℝ, Continuous f → (∃ M : ℝ, ∀ y, |f y| ≤ M) →
      ∀ ε : ℝ, 0 < ε → ∃ κ₀ : ℝ, 0 < κ₀ ∧
      ∀ (d L : ℕ) (q : Matrix (Fin d) (Fin d) ℂ), qᴴ = q → q ≠ 0 → trace q = 0 →
      ∀ n : ℤ, ¬ (L : ℤ) ∣ n → 3 ≤ L →
        kappa (waveNumber L n) < κ₀ →
        ∀ μ : MeasureTheory.Measure ℝ, MeasureTheory.IsProbabilityMeasure μ →
          μ.map (fun ω => -ω) = μ →
          (∀ t : ℝ, 0 ≤ t →
            corrF L q J r (waveNumber L n) t = ((∫ ω, Real.cos (ω * t) ∂μ : ℝ) : ℂ)) →
          |(∫ ω, f (ω / (diffusionConstant J r * kappa (waveNumber L n) ^ 2)) ∂μ) -
            ∫ y, f y / (π * (1 + y ^ 2))| < ε := by
  intro J r hr f hf hfb ε hε
  obtain ⟨κ₀, hκ₀, h⟩ := noiseCauchyLimit J r hr f hf hfb ε hε
  exact ⟨κ₀, hκ₀, fun d L q hq hq0 hqt n hn hL =>
    h d L q hq hq0 hqt n hn (window_of_three_le hL hn)⟩

end Kpz.Noise
