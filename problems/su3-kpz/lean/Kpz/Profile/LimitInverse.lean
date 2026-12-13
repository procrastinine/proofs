import Kpz.Profile.LimitComparison
import Kpz.Profile.LimitUniform
import Kpz.Profile.WavePhase
import Kpz.Profile.WaveMoments

/-!
# Identification of the profile by the averaged phase

A quantitative comparison of phase averages gives the required polynomial
Fourier estimate. In the other direction the uniform approximation to the
quotient and the inverse-square momentum tail give convergence in L¹. This
also bounds the inverse transform uniformly over all spatial arguments.
-/
noncomputable section
open Real Matrix MeasureTheory Set Filter
open scoped Topology
namespace Kpz.Profile

open Kpz.Transport
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
variable {P Ψ : ℝ → ℝ → ℝ → ℝ} {Φ : ℝ → ℝ → ℝ} {G : ℝ → ℝ}

private lemma polynomial_cost (m : ℕ) (ξ : ℝ) :
    (2 + |2*π*ξ|)^m ≤ (2+2*π)^m * (1 + |ξ|^m) := by
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2*π)]
  by_cases hx : |ξ| ≤ 1
  · have he := mul_le_of_le_one_right (show (0:ℝ) ≤ 2*π by positivity) hx
    exact (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl he) m).trans
      (le_mul_of_one_le_right (by positivity) (by simp [pow_nonneg (abs_nonneg ξ)]))
  · have he : 2 + 2*π*|ξ| ≤ (2+2*π)*|ξ| := by linarith
    apply (pow_le_pow_left₀ (by positivity) he m).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Recover control of every Fourier frequency from just the time-zero and
time-one phase estimates. -/
theorem CommonPhaseLimit.fourierComparison (h : CommonPhaseLimit (phaseMean q) Ψ Φ)
    (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0) :
    FourierComparison (wave q) := by
  obtain ⟨m, b, C, hb, hC, hr, _⟩ := h
  obtain ⟨N₀, h₀⟩ := eventually_atTop.mp hr
  refine ⟨m, b, 8*π*C*(2+2*π)^m, hb, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop N₀, eventually_gt_atTop (0:ℝ)] with N hN hn M hm _ ξ
  let x := 2*π*ξ
  let D (L : ℝ) := phaseMean q L x 1 - phaseMean q L x 0
  have hu (L : ℝ) (hl : N ≤ L) :
      |D L - (Φ x 1 - Φ x 0)| ≤ 2*C * (2 + |x|)^m * N^(-b) := by
    have hL := h₀ L (hN.trans hl)
    have ht := hL x 1
    rw [abs_one, show 1 + |x| + 1 = 2 + |x| by ring] at ht
    have hs := hL x 0
    rw [abs_zero, add_zero] at hs
    have hv := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + |x|) (by linarith : 1 + |x| ≤ 2 + |x|) m
    have hM := hn.trans_le hl
    have hw := Real.rpow_le_rpow_of_nonpos hn hl (neg_nonpos.mpr hb.le)
    unfold D
    rw [sub_sub_sub_comm]
    apply (abs_sub _ _).trans
    calc _ ≤ C * (2 + |x|)^m * N^(-b) + C * (2 + |x|)^m * N^(-b) :=
          add_le_add (ht.trans (by gcongr)) (hs.trans (by gcongr))
      _ = _ := by ring
  have hv := abs_sub_le (D N) (Φ x 1 - Φ x 0) (D M)
  rw [abs_sub_comm (Φ x 1 - Φ x 0) (D M)] at hv
  have hw : |D N - D M| ≤ 4*C * (2 + |x|)^m * N^(-b) := by
    linarith only [hv, hu N le_rfl, hu M hm]
  rw [spectrum_wave hd hH h0 htr hn, spectrum_wave hd hH h0 htr (hn.trans_le hm),
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← mul_sub, abs_mul,
    abs_of_pos (by positivity : (0:ℝ) < 2*π)]
  apply (mul_le_mul_of_nonneg_left hw (by positivity)).trans
  calc _ ≤ 2*π * (4*C * ((2+2*π)^m * (1 + |ξ|^m)) * N^(-b)) := by
          unfold x
          gcongr
          exact polynomial_cost m ξ
    _ = _ := by ring

theorem CommonPhaseLimit.physical_tendsto (h : CommonPhaseLimit P Ψ Φ) (x t : ℝ) :
    Tendsto (fun N => P N x t) atTop (𝓝 (Φ x t)) := by
  obtain ⟨m, _, C, hb, _, hr, _⟩ := h
  exact tendsto_of_power_rate (C := C * (1 + |x| + |t|)^m) hb
    (hr.mono fun _ he => he x t)

theorem CommonPhaseLimit.classical_tendsto (h : CommonPhaseLimit P Ψ Φ) (x t : ℝ) :
    Tendsto (fun ε => Ψ ε x t) (𝓝[>] 0) (𝓝 (Φ x t)) := by
  obtain ⟨m, _, C, _, _, _, hr⟩ := h
  have he : Tendsto (fun ε : ℝ => ε^(1/4:ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow (by norm_num : (1/4:ℝ) ≠ 0)] using
      ((Real.continuousAt_rpow_const 0 (1/4) (Or.inr (by norm_num))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0)))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (g := fun ε => C * (1+|x|+|t|)^m * ε^(1/4:ℝ))
    (.of_forall fun _ => norm_nonneg _)
    (hr.mono fun ε hε => by rw [Real.norm_eq_abs]; exact hε x t)
  simpa only [mul_zero] using he.const_mul (C * (1 + |x| + |t|)^m)

/-- The inverse transform in angular coordinates. -/
def inverseWave (G : ℝ → ℝ) (x : ℝ) : ℝ := (∫ p, cos (x*p) * G p) / (2*π)

lemma inverseWave_wave (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0)
    {N : ℝ} (hn : 0 < N) (x : ℝ) :
    inverseWave (wave q N) x = phaseMean q N x 1 - phaseMean q N x 0 := by
  have hs := spectrum_wave hd hH h0 htr hn (x/(2*π))
  rw [spectrum_even (wave_integrable hH h0 htr N) (wave_even hd hH h0 htr hn),
    mul_div_cancel₀ _ (by positivity : (2:ℝ)*π ≠ 0)] at hs
  rw [inverseWave, Complex.ofReal_injective hs]
  exact mul_div_cancel_left₀ _ (by positivity : (2:ℝ)*π ≠ 0)

namespace StrongLimit

theorem quadratic_bound (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (htr : trace q = 0) (p : ℝ) : p^2 * G p ≤ 2 := by
  have hi := (abs_le.mp (h.response_bounds hd hH h0 htr p)).1
  unfold response at hi
  linarith only [hi]

theorem integrable (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (htr : trace q = 0) : Integrable G := by
  obtain ⟨A, _, hu⟩ := h.bounded hd hH h0 htr
  apply (integrable_inv_one_add_sq.const_mul (A + 2)).mono' h.continuous.aestronglyMeasurable
  filter_upwards with p
  rw [Real.norm_of_nonneg (h.nonneg p), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  linarith only [hu p, h.quadratic_bound hd hH h0 htr p]

/-- A uniform error of order N to the power −c costs only half of the exponent
after integration over the full wavevector axis. -/
theorem integral_error (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (htr : trace q = 0) {N c C : ℝ} (hn : 0 < N)
    (he : ∀ p : ℝ, |wave q N p - G p| ≤ C * N^(-c)) :
    (∫ p, |wave q N p - G p|) ≤ (C+10) * π * N^(-(c/2)) := by
  let a := N^(-(c/2))
  have ha : 0 < a := Real.rpow_pos_of_pos hn _
  have ha₂ : a^2 = N^(-c) := by
    unfold a
    rw [← Real.rpow_mul_natCast hn.le]
    push_cast
    congr 1
    ring
  have hI := (integrable_inv_one_add_sq.comp_mul_left' ha.ne').const_mul ((C+10) * a^2)
  have hL := ((wave_integrable hH h0 htr N).sub (h.integrable hd hH h0 htr)).abs
  apply (integral_mono hL hI (fun p => ?_)).trans_eq
  · rw [integral_const_mul, Measure.integral_comp_mul_left (fun y : ℝ => (1 + y^2)⁻¹) a,
      integral_univ_inv_one_add_sq, smul_eq_mul, abs_of_pos (inv_pos.mpr ha)]
    change _ = (C+10) * π * a
    field_simp
  · have ht : p^2 * |wave q N p - G p| ≤ 10 := by
      have hh := abs_sub (wave q N p) (G p)
      rw [abs_of_nonneg (wave_nonneg q N p), abs_of_nonneg (h.nonneg p)] at hh
      linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg p),
        h.quadratic_bound hd hH h0 htr p, wave_tail hd hH h0 htr hn p]
    have hp := he p
    rw [← ha₂] at hp
    rw [Pi.sub_apply, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    linarith only [hp, mul_le_mul_of_nonneg_left ht (sq_nonneg a)]

private lemma cos_multiplier {f : ℝ → ℝ} (hf : Integrable f) (x : ℝ) :
    Integrable (fun p => cos (x*p) * f p) :=
  hf.bdd_mul (c := 1) (by fun_prop)
    (.of_forall fun _ => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)

/-- The bound on the inverse transform is independent of the spatial argument. -/
theorem inverse_error (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (htr : trace q = 0) {N c C : ℝ} (hn : 0 < N)
    (he : ∀ p : ℝ, |wave q N p - G p| ≤ C * N^(-c)) (x : ℝ) :
    |phaseMean q N x 1 - phaseMean q N x 0 - inverseWave G x| ≤
      (C+10)/2 * N^(-(c/2)) := by
  rw [← inverseWave_wave hd hH h0 htr hn, inverseWave, inverseWave, ← sub_div, abs_div,
    abs_of_pos (by positivity : (0:ℝ) < 2*π), div_le_iff₀ (by positivity),
    ← integral_sub (cos_multiplier (wave_integrable hH h0 htr N) x)
      (cos_multiplier (h.integrable hd hH h0 htr) x), ← Real.norm_eq_abs]
  have hi := ((wave_integrable hH h0 htr N).sub (h.integrable hd hH h0 htr)).abs
  apply (norm_integral_le_of_norm_le hi ?_).trans
  · exact (h.integral_error hd hH h0 htr hn he).trans_eq (by ring)
  · filter_upwards with p
    rw [← mul_sub, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)

/-- Identification of the inverse transform and its classical approximation. -/
theorem inverse_formula (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (htr : trace q = 0) (hp : CommonPhaseLimit (phaseMean q) Ψ Φ) (x : ℝ) :
    inverseWave G x = Φ x 1 - Φ x 0 ∧
    Tendsto (fun ε => Ψ ε x 1 - Ψ ε x 0) (𝓝[>] 0) (𝓝 (inverseWave G x)) := by
  obtain ⟨c, C, hc, _, hr⟩ := h.rate
  have he : Tendsto (fun N => phaseMean q N x 1 - phaseMean q N x 0) atTop (𝓝 (inverseWave G x)) := by
    apply tendsto_of_power_rate (C := (C+10)/2) (by positivity : 0 < c/2)
    filter_upwards [hr, eventually_gt_atTop (0:ℝ)] with N hN hn
    exact h.inverse_error hd hH h0 htr hn hN x
  have hΦ := tendsto_nhds_unique he ((hp.physical_tendsto x 1).sub (hp.physical_tendsto x 0))
  refine ⟨hΦ, ?_⟩
  rw [hΦ]
  exact (hp.classical_tendsto x 1).sub (hp.classical_tendsto x 0)

end StrongLimit

/-- The two finite-scale inputs imply a unique limiting profile. The classical
phase difference determines its inverse transform. -/
theorem profile_of_comparison (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0)
    (htr : trace q = 0) (hp : PhaseComparison (phaseMean q) Ψ) (hr : Resolution (wave q)) :
    ∃ (Φ : ℝ → ℝ → ℝ) (G : ℝ → ℝ), CommonPhaseLimit (phaseMean q) Ψ Φ ∧ StrongLimit q G ∧
      ∀ x : ℝ, inverseWave G x = Φ x 1 - Φ x 0 ∧
        Tendsto (fun ε => Ψ ε x 1 - Ψ ε x 0) (𝓝[>] 0) (𝓝 (inverseWave G x)) := by
  obtain ⟨Φ, hΦ⟩ := hp.common_limit
  obtain ⟨G, hG⟩ := strongLimit_of_fourier_resolution hd hH h0 htr
    (hΦ.fourierComparison hd hH h0 htr) hr
  exact ⟨Φ, G, hΦ, hG, hG.inverse_formula hd hH h0 htr hΦ⟩

end Kpz.Profile
