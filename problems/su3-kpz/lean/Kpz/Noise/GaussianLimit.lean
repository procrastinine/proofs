import Kpz.Noise.Diffusive
import Kpz.Noise.GaussianDefs
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! **The infinite-volume correlation is diffusive** (thm:noise-diffusion (ii)): proof of
`Kpz.Noise.NoiseGaussianLimit`.

The limit `c_t(x)` is `Kpz.Noise.infCorr` (`Kpz.Noise.InfVolume`). For a continuous integrable
`φ` with integrable Fourier transform, Fourier inversion and the absolute summability of `c_t`
give (proof of thm:noise-diffusion (ii), last sentence; Mathlib's Fourier transform is `𝓕φ(ξ) = ∫ e^{-2πixξ} φ(x) dx`)

  `Σ_x φ(εx) c_t(x) = ∫ 𝓕φ(ξ) F_∞(2πεξ, t) dξ` (`tsum_eq_integral_infF`).

With `t = τ₀/ε²`, the integrand tends to `𝓕φ(ξ) e^{-𝒟(2πξ)²τ₀}` for every `ξ ≠ 0`
(`Kpz.Noise.tendsto_infF`) and is dominated by `|𝓕φ|` because `|F_∞| ≤ 1`. Dominated convergence
and the Fourier transform of the Gaussian (`integral_gauss_fourier`) give the Gaussian limit. -/

noncomputable section
open Matrix Filter Topology MeasureTheory Real
open scoped FourierTransform

namespace Kpz.Noise

variable {d : ℕ}

/-! ### Fourier analysis on `ℝ` -/

/-- The Fourier transform is self-adjoint: `∫ 𝓕φ · g = ∫ φ · 𝓕g`. -/
theorem integral_fourier_smul_eq (φ g : ℝ → ℂ) (hφ : Integrable φ) (hg : Integrable g) :
    ∫ ξ, 𝓕 φ ξ • g ξ = ∫ x, φ x • 𝓕 g x := by
  have hL : Continuous fun p : ℝ × ℝ => (innerₗ ℝ p.1) p.2 := by
    simp only [innerₗ_apply_apply]
    exact continuous_inner
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume) (ν := volume)
    (e := Real.fourierChar) (L := innerₗ ℝ) (f := φ) (g := g) Real.continuous_fourierChar hL hφ hg
  have e1 : ∀ ξ, VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ) φ ξ = 𝓕 φ ξ :=
    fun ξ => rfl
  have e2 : ∀ x, VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ).flip g x =
      𝓕 g x := by
    intro x
    rw [Real.fourier_eq]
    unfold VectorFourier.fourierIntegral
    congr 1
    funext ξ
    simp only [LinearMap.flip_apply, innerₗ_apply_apply, real_inner_comm]
  simp only [e1, e2] at h
  exact h

/-- Fourier inversion: `φ(y) = ∫ e^{2πiyξ} 𝓕φ(ξ) dξ`. -/
theorem eq_integral_fourier {φ : ℝ → ℂ} (hφc : Continuous φ) (hφi : Integrable φ)
    (hFi : Integrable (𝓕 φ)) (y : ℝ) :
    φ y = ∫ ξ, Complex.exp (↑(2 * π * (y * ξ)) * Complex.I) * 𝓕 φ ξ := by
  have h := congrFun (Continuous.fourierInv_fourier_eq hφc hφi hFi) y
  rw [← h, Real.fourierInv_eq']
  congr 1

/-- `|φ(u)| ≤ ∫ |𝓕φ|`; in particular `φ` is bounded. -/
theorem norm_le_integral_norm_fourier {φ : ℝ → ℂ} (hφc : Continuous φ) (hφi : Integrable φ)
    (hFi : Integrable (𝓕 φ)) (u : ℝ) : ‖φ u‖ ≤ ∫ ξ, ‖𝓕 φ ξ‖ := by
  have h := congrFun (Continuous.fourierInv_fourier_eq hφc hφi hFi) u
  rw [← h, Real.fourierInv_eq_fourier_neg]
  exact Real.norm_fourier_le_integral_norm _ _

/-- The Gaussian: `∫ e^{-𝒟(2πξ)²τ₀} 𝓕φ(ξ) dξ = ∫ φ(u) e^{-u²/(4𝒟τ₀)} / √(4π𝒟τ₀) du`. -/
theorem integral_gauss_fourier {φ : ℝ → ℂ} (hφi : Integrable φ) {D τ₀ : ℝ} (hD : 0 < D)
    (hτ : 0 < τ₀) :
    ∫ ξ, ((Real.exp (-(D * (2 * π * ξ) ^ 2 * τ₀)) : ℝ) : ℂ) * 𝓕 φ ξ =
      ∫ u, φ u * ((Real.exp (-u ^ 2 / (4 * D * τ₀)) / Real.sqrt (4 * π * D * τ₀) : ℝ) : ℂ) := by
  set b : ℝ := 4 * π * D * τ₀ with hb
  have hb0 : 0 < b := by positivity
  have hbre : 0 < (b : ℂ).re := by simpa using hb0
  set g : ℝ → ℂ := fun x => Complex.exp (-↑π * (b : ℂ) * ↑x ^ 2) with hg
  have hgi : Integrable g := by
    have h := integrable_cexp_neg_mul_sq (b := (π : ℂ) * b) (by simpa using by positivity)
    refine h.congr (Eventually.of_forall fun x => ?_)
    simp only [hg]
    ring_nf
  have hG : 𝓕 g = fun t : ℝ => 1 / (b : ℂ) ^ (1 / 2 : ℂ) * Complex.exp (-↑π / ↑b * ↑t ^ 2) :=
    fourier_gaussian_pi hbre
  have h1 := integral_fourier_smul_eq φ g hφi hgi
  rw [hG] at h1
  have hsq : (b : ℂ) ^ (1 / 2 : ℂ) = ((√b : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hb0.le]
    norm_num
  convert h1 using 1
  · congr 1
    funext ξ
    rw [smul_eq_mul, mul_comm]
    congr 1
    simp only [hg]
    rw [Complex.ofReal_exp]
    congr 1
    rw [hb]
    push_cast
    ring
  · congr 1
    funext u
    rw [smul_eq_mul, hsq]
    congr 1
    have hs : √b ≠ 0 := (Real.sqrt_pos.2 hb0).ne'
    rw [Complex.ofReal_div, Complex.ofReal_exp]
    rw [div_eq_inv_mul, one_div]
    congr 1
    congr 1
    rw [hb]
    push_cast
    field_simp

/-! ### The proof of `NoiseGaussianLimit` -/

theorem summable_mul_infCorr {q : Matrix (Fin d) (Fin d) ℂ} (hq : qᴴ = q) (hq0 : q ≠ 0)
    (hqt : trace q = 0) {J r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) {φ : ℝ → ℂ}
    (hφc : Continuous φ) (hφi : Integrable φ) (hFi : Integrable (𝓕 φ)) (ε : ℝ) :
    Summable fun x : ℤ => φ (ε * x) * infCorr d q J r t x := by
  refine Summable.of_norm_bounded (g := fun x => (∫ ξ, ‖𝓕 φ ξ‖) * ‖infCorr d q J r t x‖)
    ((summable_norm_infCorr hq hq0 hqt hr ht).mul_left _) fun x => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_le_integral_norm_fourier hφc hφi hFi _) (norm_nonneg _)

/-- `Σ_x φ(εx) c_t(x) = ∫ F_∞(2πεξ, t) 𝓕φ(ξ) dξ`. -/
theorem tsum_eq_integral_infF {q : Matrix (Fin d) (Fin d) ℂ} (hq : qᴴ = q) (hq0 : q ≠ 0)
    (hqt : trace q = 0) {J r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) {φ : ℝ → ℂ}
    (hφc : Continuous φ) (hφi : Integrable φ) (hFi : Integrable (𝓕 φ)) (ε : ℝ) :
    ∑' x : ℤ, φ (ε * x) * infCorr d q J r t x =
      ∫ ξ, infF d q J r (ε * (2 * π * ξ)) t * 𝓕 φ ξ := by
  have hterm : ∀ x : ℤ, φ (ε * x) * infCorr d q J r t x =
      ∫ ξ, Complex.exp (Complex.I * ↑(ε * (2 * π * ξ)) * x) * infCorr d q J r t x * 𝓕 φ ξ := by
    intro x
    rw [eq_integral_fourier hφc hφi hFi (ε * x), ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only []
    have e : Complex.exp (↑(2 * π * (ε * ↑x * ξ)) * Complex.I) =
        Complex.exp (Complex.I * ↑(ε * (2 * π * ξ)) * ↑x) := by
      congr 1
      push_cast
      ring
    rw [e]
    ring
  have hFint : ∀ x : ℤ, Integrable fun ξ : ℝ =>
      Complex.exp (Complex.I * ↑(ε * (2 * π * ξ)) * x) * infCorr d q J r t x * 𝓕 φ ξ := by
    intro x
    have hb : ∀ ξ : ℝ,
        ‖Complex.exp (Complex.I * ↑(ε * (2 * π * ξ)) * x) * infCorr d q J r t x‖ ≤
          ‖infCorr d q J r t x‖ := fun ξ => by
      rw [norm_mul, norm_cexp_I_mul, one_mul]
    exact Integrable.bdd_mul hFi (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall hb)
  have hnorm : ∀ x : ℤ, ∫ ξ : ℝ,
      ‖Complex.exp (Complex.I * ↑(ε * (2 * π * ξ)) * x) * infCorr d q J r t x * 𝓕 φ ξ‖ =
        ‖infCorr d q J r t x‖ * ∫ ξ, ‖𝓕 φ ξ‖ := by
    intro x
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only []
    rw [norm_mul, norm_mul, norm_cexp_I_mul, one_mul]
  simp_rw [hterm]
  rw [integral_tsum_of_summable_integral_norm hFint (by
    simp_rw [hnorm]
    exact (summable_norm_infCorr (J := J) hq hq0 hqt hr ht).mul_right _)]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only []
  rw [tsum_mul_right, infF]

/-- **The infinite-volume correlation is diffusive with `𝒟 = r + J²/r`** (thm:noise-diffusion
(ii)). -/
theorem noiseGaussianLimit : NoiseGaussianLimit := by
  intro d q hq hq0 hqt J r hr
  refine ⟨infCorr d q J r, fun t ht x => tendsto_infCorr hq hq0 hqt hr ht x,
    fun t ht => summable_norm_infCorr hq hq0 hqt hr ht, ?_⟩
  intro φ hφc hφi hFi τ₀ hτ
  have hD := diffusionConstant_pos (J := J) hr
  have ht : ∀ ε : ℝ, 0 ≤ τ₀ / ε ^ 2 := fun ε => by positivity
  refine ⟨fun ε _ => summable_mul_infCorr hq hq0 hqt hr (ht ε) hφc hφi hFi ε, ?_⟩
  simp_rw [tsum_eq_integral_infF hq hq0 hqt hr (ht _) hφc hφi hFi]
  rw [← integral_gauss_fourier hφi hD hτ]
  have hne : ∀ᵐ ξ : ℝ ∂volume, ξ ≠ 0 := by
    rw [ae_iff]
    simp
  refine tendsto_integral_filter_of_dominated_convergence (fun ξ => ‖𝓕 φ ξ‖)
    (Eventually.of_forall fun ε => ?_) (Eventually.of_forall fun ε => Eventually.of_forall
      fun ξ => ?_) hFi.norm ?_
  · exact (((continuous_infF (J := J) hq hq0 hqt hr (ht ε)).comp
      (by fun_prop : Continuous fun ξ : ℝ => ε * (2 * π * ξ))).aestronglyMeasurable).mul
      hFi.aestronglyMeasurable
  · rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_infF_le_one hq hq0 hqt hr (ht ε) _)
  · filter_upwards [hne] with ξ hξ
    have hp : 2 * π * ξ ≠ 0 := mul_ne_zero (by positivity) hξ
    exact (tendsto_infF (J := J) hq hq0 hqt hr hp hτ).mul_const _

end Kpz.Noise
