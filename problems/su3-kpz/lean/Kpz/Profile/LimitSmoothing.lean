import Kpz.Profile.Wave

/-!
# Recovering a single wave from averaged estimates

A fixed smooth probability density on the unit ball tests a rescaled translate
of an integrable function. Its inverse Fourier transform has all polynomial
moments, so an error growing polynomially in Fourier space still bounds the
test uniformly in the centre.
-/
noncomputable section
open Real MeasureTheory Set Filter SchwartzMap FourierTransform
open scoped Topology
namespace Kpz.Profile

/-- Mathlib's Fourier transform on real-valued integrable functions, with frequency in cycles. -/
def spectrum (f : ℝ → ℝ) : ℝ → ℂ := 𝓕 (fun z => (f z : ℂ))

lemma spectrum_sub {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    spectrum (fun z => f z - g z) x = spectrum f x - spectrum g x := by
  simp only [spectrum, Complex.ofReal_sub, Real.fourier_eq, smul_sub]
  exact integral_sub ((Real.fourierIntegral_convergent_iff x).mpr hf.ofReal)
    ((Real.fourierIntegral_convergent_iff x).mpr hg.ofReal)

private lemma norm_spectrum_affine (f : ℝ → ℝ) (p x : ℝ) {h : ℝ} (hh : 0 < h) :
    ‖spectrum (fun z => f (p + h*z)) x‖ = h⁻¹ * ‖spectrum f (x/h)‖ := by
  let g (y : ℝ) := Complex.exp (((-2*π*y*(x/h) : ℝ) : ℂ) * Complex.I) * f y
  let a := 2*π*p*(x/h)
  have he : spectrum (fun z => f (p+h*z)) x =
      Complex.exp ((a : ℂ) * Complex.I) * ∫ z : ℝ, g (p + h*z) := by
    rw [spectrum, Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    dsimp only [g, smul_eq_mul]
    rw [← mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
    rw [show a + -2*π*(p+h*z)*(x/h) = -2*π*z*x by unfold a; field_simp; ring]
  rw [he, Measure.integral_comp_mul_left (fun z : ℝ => g (p + z)), integral_add_left_eq_self,
    norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_smul, Real.norm_eq_abs,
    abs_abs, abs_of_pos (inv_pos.mpr hh), spectrum, Real.fourier_real_eq_integral_exp_smul]
  rfl

private lemma integral_schwartz_pair (b : 𝓢(ℝ, ℂ)) {f : ℝ → ℝ} (hf : Integrable f) :
    (∫ z : ℝ, b z * f z) = ∫ x, (𝓕⁻ b) x * spectrum f x := by
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
    continuous_fourierChar continuous_inner ((𝓕⁻ b).integrable (μ := (volume : Measure ℝ))) (hf.ofReal (𝕜 := ℂ))
  have h' : (∫ z : ℝ, (𝓕 (𝓕⁻ b)) z * (f z : ℂ)) = ∫ x, (𝓕⁻ b) x * spectrum f x := by
    simpa only [flip_innerₗ, smul_eq_mul] using! h
  rwa [fourier_fourierInv_eq] at h'

private def bump : ContDiffBump (0 : ℝ) :=
  ⟨1/2, 1, by norm_num, by norm_num⟩

private def density : 𝓢(ℝ, ℂ) :=
  have hc : HasCompactSupport (Complex.ofRealCLM ∘ bump.normed volume) :=
    bump.hasCompactSupport_normed.comp_left rfl
  hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp bump.contDiff_normed)

private def densityBound (m : ℕ) (x : ℝ) := (1 + |x|^m) * ‖(𝓕⁻ density) x‖

private lemma densityBound_integrable (m : ℕ) : Integrable (densityBound m) := by
  let φ : 𝓢(ℝ, ℂ) := 𝓕⁻ density
  have hi : Integrable (fun x : ℝ => ‖φ x‖) volume := (φ.integrable (μ := volume)).norm
  have hj : Integrable (fun x : ℝ => |x|^m * ‖φ x‖) volume := by
    simpa only [Real.norm_eq_abs] using φ.integrable_pow_mul volume m
  unfold densityBound
  simp only [add_mul, one_mul]
  exact hi.add hj

private lemma densityBound_nonneg (m : ℕ) (x : ℝ) : 0 ≤ densityBound m x := by
  unfold densityBound
  positivity

private lemma density_error {f : ℝ → ℝ} (hf : Integrable f) {a ω : ℝ}
    (ho : ∀ z : ℝ, |z| ≤ 1 → |a - f z| ≤ ω) :
    |a| ≤ ω + ‖∫ z : ℝ, density z * f z‖ := by
  have hb : Integrable (fun z : ℝ => bump.normed volume z * f z) :=
    hf.bdd_mul bump.continuous_normed.aestronglyMeasurable (.of_forall fun z => by
      rw [Real.norm_of_nonneg (bump.nonneg_normed z)]
      exact bump.normed_le_div_measure_closedBall_rIn volume z)
  have he : |a - ∫ z : ℝ, bump.normed volume z * f z| ≤ ω := by
    have hi : Integrable (fun z => bump.normed volume z * a) :=
      bump.integrable_normed.mul_const _
    have hd : ‖∫ z : ℝ, bump.normed volume z * a - bump.normed volume z * f z‖ ≤
        ∫ z : ℝ, bump.normed volume z * ω := by
      apply norm_integral_le_of_norm_le (bump.integrable_normed.mul_const _)
      filter_upwards with z
      by_cases hz : |z| ≤ 1
      · rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (bump.nonneg_normed z)]
        exact mul_le_mul_of_nonneg_left (ho z hz) (bump.nonneg_normed z)
      · have hB : bump z = 0 := bump.zero_of_le_dist (by
          rw [dist_zero_right, Real.norm_eq_abs]; exact (not_le.mp hz).le)
        simp [ContDiffBump.normed_def, hB]
    simpa only [integral_sub hi hb, integral_mul_const, bump.integral_normed, one_mul,
      Real.norm_eq_abs] using hd
  have he' : (∫ z : ℝ, density z * f z) = Complex.ofReal (∫ z : ℝ, bump.normed volume z * f z) := by
    rw [← integral_complex_ofReal]
    simp only [Complex.ofReal_mul]
    rfl
  rw [he', Complex.norm_real, Real.norm_eq_abs]
  simpa only [sub_zero] using (abs_sub_le a (∫ z : ℝ, bump.normed volume z * f z) 0).trans
    (add_le_add he le_rfl)

private lemma scale_bound {h B : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hB : 0 ≤ B)
    (m : ℕ) (x : ℝ) :
    h⁻¹ * (B * (1 + |x / h|^m)) ≤ B / h^(m+1) * (1 + |x|^m) := by
  rw [abs_div, abs_of_pos hh, div_pow]
  calc _ = B / h^(m+1) * (h^m + |x|^m) := by rw [pow_succ]; field_simp
    _ ≤ _ := by gcongr; exact pow_le_one₀ hh.le hh₁

/-- A pointwise interpolation estimate. Only the oscillation on a single short
interval and an integrable function's Fourier transform need to be bounded. -/
theorem smoothing_estimate (m : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {f : ℝ → ℝ}, Integrable f → ∀ {p h B ω : ℝ},
      0 < h → h ≤ 1 → 0 ≤ B →
      (∀ x : ℝ, ‖spectrum f x‖ ≤ B * (1 + |x|^m)) →
      (∀ z : ℝ, |z| ≤ h → |f p - f (p + z)| ≤ ω) →
      |f p| ≤ ω + A * (B / h^(m+1)) := by
  let J := ∫ x : ℝ, densityBound m x
  have hj : 0 ≤ J := integral_nonneg (densityBound_nonneg m)
  refine ⟨J + 1, by positivity, ?_⟩
  intro f hf p h B ω hh hh₁ hB hs ho
  have hi := (hf.comp_add_left p).comp_mul_left' hh.ne'
  have hz : ∀ z : ℝ, |z| ≤ 1 → |f p - f (p + h*z)| ≤ ω := by
    intro z hz
    exact ho _ (by rw [abs_mul, abs_of_pos hh]; exact mul_le_of_le_one_right hh.le hz)
  apply (density_error hi hz).trans
  rw [integral_schwartz_pair density hi]
  apply add_le_add le_rfl
  have hb : ∀ x : ℝ, ‖(𝓕⁻ density) x * spectrum (fun z => f (p + h*z)) x‖ ≤
      densityBound m x * (B / h^(m+1)) := by
    intro x
    rw [norm_mul, norm_spectrum_affine f p x hh]
    calc _ ≤ ‖(𝓕⁻ density) x‖ * (h⁻¹ * (B * (1 + |x/h|^m))) := by
           gcongr; exact hs _
      _ ≤ ‖(𝓕⁻ density) x‖ * (B / h^(m+1) * (1 + |x|^m)) :=
        mul_le_mul_of_nonneg_left (scale_bound hh hh₁ hB m x) (norm_nonneg _)
      _ = _ := by unfold densityBound; ring
  apply (norm_integral_le_of_norm_le ((densityBound_integrable m).mul_const _) (.of_forall hb)).trans
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

end Kpz.Profile
