import Kpz.Profile.WaveLimits

/-!
# Distributional convergence of the spatial correlation

Fourier inversion on the real line and absolute summability on the lattice
give the exact finite-time pairing. The uniform quadratic error then controls
all Schwartz tests at once by a single weighted integral.
-/
noncomputable section
open Real Matrix MeasureTheory Set Filter SchwartzMap FourierTransform
open scoped Topology
namespace Kpz.Profile

open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ} {G : ℝ → ℝ}

/-- Fourier transform with angular frequency, so that inversion has measure dp/(2π). -/
def angularTransform (φ : 𝓢(ℝ, ℂ)) (p : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp (((-(p*x) : ℝ) : ℂ) * Complex.I) * φ x

lemma angularTransform_eq (φ : 𝓢(ℝ, ℂ)) (p : ℝ) :
    angularTransform φ p = (𝓕 φ) (p/(2*π)) := by
  rw [angularTransform, SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with x
  rw [show -2*π*x*(p/(2*π)) = -(p*x) by field_simp]
  rfl

/-- The response of a macroscopic test to the limiting profile. -/
def testLimit (G : ℝ → ℝ) (φ : 𝓢(ℝ, ℂ)) : ℂ :=
  (∫ p, angularTransform φ p * (response G p : ℂ)) / ((2*π : ℝ) : ℂ)

lemma testLimit_cycles (G : ℝ → ℝ) (φ : 𝓢(ℝ, ℂ)) :
    testLimit G φ = ∫ ξ : ℝ, (𝓕 φ) ξ * (response G (2*π*ξ) : ℂ) := by
  have he := Measure.integral_comp_div (fun ξ => (𝓕 φ) ξ * (response G (2*π*ξ) : ℂ)) (2*π)
  have hp : (2:ℝ) * π ≠ 0 := by positivity
  simp only [mul_div_cancel₀ _ hp, abs_of_pos (show (0:ℝ) < 2*π by positivity),
    Complex.real_smul] at he
  simp only [testLimit, angularTransform_eq]
  rw [he]
  exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hp)

lemma charge_phase_sum (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0) (k t : ℝ) :
    (chargeCos q k t : ℂ) =
      ∑' x : ℤ, Complex.exp (((k*x : ℝ) : ℂ) * Complex.I) * (ct q t x : ℂ) := by
  have he : chargeCos q k t = chargeCos q (-k) t := by simp [chargeCos, neg_mul]
  rw [he, chargeCos, ← charFun_Sk_eq hH h0 htr]
  change charFun ((swapBond d).Sk q (-k)) t = _
  rw [(swapBond d).charFun_Sk htr]
  unfold Bond.phi
  apply tsum_congr
  intro x
  rw [(swapBond d).inner_ev_U_Sh_ev hH h0, Bond.corr_even swapBond_rv_h,
    ← (swapBond d).ct_eq hH]
  unfold Setting.ph
  push_cast
  rw [show -(Complex.I * -(k:ℂ) * x) = k * (x:ℂ) * Complex.I by ring]

private lemma schwartz_inverse (φ : 𝓢(ℝ, ℂ)) (y : ℝ) :
    (∫ ξ : ℝ, (𝓕 φ) ξ * Complex.exp (((2*π*ξ*y : ℝ) : ℂ) * Complex.I)) = φ y := by
  have he := congrFun (congrArg (fun g : 𝓢(ℝ, ℂ) => (g : ℝ → ℂ)) (fourierInv_fourier_eq (F := 𝓢(ℝ, ℂ)) φ)) y
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg,
    Real.fourier_real_eq_integral_exp_smul] at he
  simpa only [neg_mul, mul_neg, neg_neg, smul_eq_mul, mul_comm (Complex.exp _)] using he

/-- Fourier inversion before passage to the long-time limit. -/
theorem spatial_test_identity (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0)
    (a t : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    (∑' x : ℤ, φ ((x:ℝ)/a) * (ct q t x : ℂ)) =
      ∫ ξ : ℝ, (𝓕 φ) ξ * (chargeCos q (2*π*ξ/a) t : ℂ) := by
  have hc : Summable (fun x : ℤ => |ct q t x|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
      (fun x => le_mul_of_one_le_left (abs_nonneg _) (by simp [sq_nonneg]))
      (Bond.ct_summable (η := swapBond d) htr t)
  let F (x : ℤ) (ξ : ℝ) :=
    (𝓕 φ) ξ * (Complex.exp ((((2*π*ξ/a)*x : ℝ) : ℂ) * Complex.I) * (ct q t x : ℂ))
  have hi : Integrable (fun ξ : ℝ => ‖(𝓕 φ) ξ‖) := ((𝓕 φ).integrable (μ := volume)).norm
  have hn (x : ℤ) (ξ : ℝ) : ‖F x ξ‖ = ‖(𝓕 φ) ξ‖ * |ct q t x| := by
    simp only [F, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs, one_mul]
  have hF (x : ℤ) : Integrable (F x) := by
    have hφ := (𝓕 φ).continuous
    exact (hi.mul_const _).mono' (by unfold F; fun_prop) (.of_forall fun ξ => (hn x ξ).le)
  have hS : Summable (fun x : ℤ => ∫ ξ : ℝ, ‖F x ξ‖) := by
    simp only [hn, integral_mul_const]
    exact hc.mul_left _
  have he (x : ℤ) : (∫ ξ : ℝ, F x ξ) = φ ((x:ℝ)/a) * (ct q t x : ℂ) := by
    simp only [F, ← mul_assoc, show ∀ ξ : ℝ, 2*π*ξ/a*x = 2*π*ξ*(x/a) by intro; ring]
    rw [integral_mul_const, schwartz_inverse]
  rw [← tsum_congr he, integral_tsum_of_summable_integral_norm hF hS]
  simp only [F, tsum_mul_left, charge_phase_sum hH h0 htr]

private lemma response_integrable (φ : 𝓢(ℝ, ℂ)) {f : ℝ → ℝ}
    (hc : Continuous f) (hb : ∀ k, |f k| ≤ 1) :
    Integrable (fun ξ : ℝ => (𝓕 φ) ξ * (f (2*π*ξ) : ℂ)) := by
  apply ((𝓕 φ).integrable (μ := volume)).mul_bdd (c := 1)
  · exact (Complex.continuous_ofReal.comp (hc.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  · filter_upwards with ξ
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hb (2*π*ξ)

namespace StrongLimit

/-- A single rate, uniform over all tests with bounded second absolute Fourier moment. -/
theorem schwartz_rate (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (htr : trace q = 0) {c C : ℝ} (hC : 0 < C)
    (hr : ∀ᶠ N : ℝ in atTop, ∀ p : ℝ, |wave q N p - G p| ≤ C * N^(-c)) :
    ∀ᶠ t : ℝ in atTop, ∀ φ : 𝓢(ℝ, ℂ),
      ‖(∑' x : ℤ, φ ((x:ℝ)/t^(2/3:ℝ)) * (ct q t x : ℂ)) - testLimit G φ‖ ≤
        ((2*π)^2*(8+C)) * (∫ ξ : ℝ, ‖ξ‖^2 * ‖(𝓕 φ) ξ‖) * t^(-(min c 4/3)) := by
  have hn := tendsto_rpow_atTop (show (0:ℝ) < 1/3 by norm_num)
  filter_upwards [eventually_gt_atTop (0:ℝ), hn.eventually hr, hn.eventually_ge_atTop 1]
    with t ht hr' ht' φ
  have he := response_estimate hd hH h0 htr hC ht' hr'
  have hi := response_integrable φ (f := fun k => chargeCos q (k / t^(2/3:ℝ)) t)
    ((chargeCos_continuous hd hH h0 htr t).comp (continuous_id.div_const _))
    (fun _ => chargeCos_bounds hd hH h0 htr _ _)
  have hg := response_integrable φ h.response_continuous (h.response_bounds hd hH h0 htr)
  rw [spatial_test_identity hH h0 htr, testLimit_cycles, ← integral_sub hi hg]
  have hJ := (((𝓕 φ).integrable_pow_mul volume 2).const_mul
    ((2*π)^2*(8+C))).mul_const (t^(-(min c 4/3)))
  rw [← integral_const_mul, ← integral_mul_const]
  apply norm_integral_le_of_norm_le hJ
  filter_upwards with ξ
  rw [← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hξ := he (2*π*ξ)
  rw [scale_cube ht, scale_square ht, scale_rate ht] at hξ
  apply (mul_le_mul_of_nonneg_left hξ (norm_nonneg _)).trans_eq
  rw [Real.norm_eq_abs, sq_abs]
  ring

private lemma complex_power_limit {f : ℝ → ℂ} {z : ℂ} {c C : ℝ} (hc : 0 < c)
    (hr : ∀ᶠ t : ℝ in atTop, ‖f t - z‖ ≤ C * t^(-c)) : Tendsto f atTop (𝓝 z) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) hr
  simpa only [mul_zero] using (tendsto_rpow_neg_atTop hc).const_mul C

theorem schwartz_tendsto (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (htr : trace q = 0) (φ : 𝓢(ℝ, ℂ)) :
    Tendsto (fun t : ℝ => ∑' x : ℤ, φ ((x:ℝ)/t^(2/3:ℝ)) * (ct q t x : ℂ))
      atTop (𝓝 (testLimit G φ)) := by
  obtain ⟨c, C, hc, hC, hr⟩ := h.rate
  apply complex_power_limit (c := min c 4/3)
    (C := ((2*π)^2*(8+C)) * (∫ ξ : ℝ, ‖ξ‖^2 * ‖(𝓕 φ) ξ‖)) (by positivity)
  exact (h.schwartz_rate hd hH h0 htr hC hr).mono (fun _ he => he φ)

end StrongLimit
end Kpz.Profile
