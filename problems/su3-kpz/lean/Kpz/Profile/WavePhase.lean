import Kpz.Profile.LimitSmoothing

/-!
# The averaged phase and the physical wave

Conditioning the phase on lattice momentum replaces the frequency variable
by the charge response. Subtracting the zero-time term then gives the
Fourier transform of the quotient, with the full Brillouin-zone normalization.
-/
noncomputable section
open Real Matrix MeasureTheory Set Filter FourierTransform
open scoped Topology
namespace Kpz.Profile

open Kpz.Fibre Kpz.Setting Kpz.Rows Kpz.Transport Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

/-- The averaged phase after conditioning on momentum. Its spatial scale is N²
and its time scale is N³. -/
def phaseMean (q : Matrix (Fin d) (Fin d) ℂ) (N x t : ℝ) : ℝ :=
  (∫ k, (1 - cos (x*N^2*k) * chargeCos q k (t*N^3)) / Dk k^2 ∂brillouin) / N^2

lemma cosine_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) :
    Integrable (fun r => cos (f r)) μ :=
  (integrable_const (1:ℝ)).mono' hf.cos.aestronglyMeasurable
    (.of_forall fun _ => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)

lemma cosine_integral_le_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (f : Ω → ℝ) : |∫ r, cos (f r) ∂μ| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_const (1:ℝ)) ?_).trans_eq (by simp)
  exact .of_forall fun _ => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _

private lemma cos_expectation (μ : Measure ℝ) [IsProbabilityMeasure μ] (a b : ℝ) :
    (∫ w, 1 - cos (a + b*w) ∂μ) =
      1 - (Complex.exp ((a:ℂ) * Complex.I) * charFun μ b).re := by
  let f := fun w : ℝ => Complex.exp (((a + b*w : ℝ) : ℂ) * Complex.I)
  have hi : Integrable f μ := (integrable_const (1:ℝ)).mono' (by unfold f; fun_prop)
    (.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
  have hc : Integrable (fun w => cos (a + b*w)) μ :=
    (integrable_const (1:ℝ)).mono' (by fun_prop)
      (.of_forall fun _ => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)
  have he : (∫ w, f w ∂μ) = Complex.exp ((a:ℂ) * Complex.I) * charFun μ b := by
    rw [charFun_apply_real, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with w
    simp only [f, Complex.ofReal_add, Complex.ofReal_mul, add_mul, Complex.exp_add]
  rw [integral_sub (integrable_const _) hc, integral_const, probReal_univ, one_smul, ← he]
  have h' : (∫ w, (f w).re ∂μ) = (∫ w, f w ∂μ).re := integral_re hi
  simpa only [f, Complex.exp_ofReal_mul_I_re] using congrArg (fun y : ℝ => 1 - y) h'

/-- The cosine of the joint phase conditioned on momentum. -/
theorem phase_conditioned (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0) (N x t k : ℝ) :
    (∫ w, 1 - cos (x*(-(N^2)*k) + t*(N^3*w)) ∂Sk q k) =
      1 - cos (x*N^2*k) * chargeCos q k (t*N^3) := by
  have : IsProbabilityMeasure (Sk q k) := (swapBond d).Sk_prob hH h0 htr k
  have he := cos_expectation (Sk q k) (-(x*N^2*k)) (t*N^3)
  rw [charFun_Sk_eq hH h0 htr, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, Real.cos_neg, mul_zero, sub_zero] at he
  simp only [show x*(-(N^2)*k) = -(x*N^2*k) by ring, ← mul_assoc t (N^3), he, chargeCos]

/-- The same expression as an iterated integral over momentum and the physical
frequency law. The spectral variables are −N² k and N³ w. -/
theorem phaseMean_joint (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0) (N x t : ℝ) :
    phaseMean q N x t =
      (∫ k, (∫ w, 1 - cos (x*(-(N^2)*k) + t*(N^3*w)) ∂Sk q k) / Dk k^2 ∂brillouin) / N^2 := by
  unfold phaseMean
  congr 1
  apply integral_congr_ae
  filter_upwards with k
  rw [phase_conditioned hH h0 htr]

private lemma departure_quadratic (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0)
    (htr : trace q = 0) (k t : ℝ) :
    departure q k t ≤ Dk k^2 * t^2 := by
  obtain ⟨_, _, hc⟩ := exists_concrete_chain hd
  obtain ⟨X, hI, _, hct⟩ := hc q hH h0 htr
  have hi : Integrable (kernT t) (Ik q k) :=
    (integrable_const (t^2)).mono' ((continuous_kernT t).aestronglyMeasurable)
      (.of_forall fun w => by rw [Real.norm_of_nonneg (kernT_nonneg _ _)]; exact kernT_le _ _)
  have hu : (∫ w, kernT t w ∂Ik q k) ≤ 2*t^2 := by
    calc _ ≤ ∫ _ : ℝ, t^2 ∂Ik q k := integral_mono hi (integrable_const _) (kernT_le _)
      _ = _ := by simp [measureReal_def, Ik_univ hH h0 htr k]
  have hx := X.one_sub_Ckt_eq_kern k t
  unfold Ckt at hx
  rw [hI, hct] at hx
  rw [departure, hx]
  exact (mul_le_mul_of_nonneg_left hu (show 0 ≤ Dk k^2/2 by positivity)).trans_eq (by ring)

/-- A uniform bound for the physical integrand near the singular point. -/
theorem phase_quotient_bound (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0)
    (htr : trace q = 0) (a b : ℝ) :
    ∀ᵐ k ∂brillouin, ‖(1 - cos (a*k) * chargeCos q k b) / Dk k^2‖ ≤ 2*a^2 + b^2 := by
  filter_upwards [ae_brillouin, ae_brillouin_Dk] with k hk hD
  have h₁ : |k| / 2 ≤ Dk k := by
    apply le_trans _ (Dk_ge_abs_jordan hk.2)
    have hp : 1/2 ≤ 2/π := (le_div_iff₀ pi_pos).mpr (by linarith [pi_lt_four])
    linarith only [mul_le_mul_of_nonneg_right hp (abs_nonneg k)]
  have h₂ : k^2 / 4 ≤ Dk k^2 := by
    simpa only [div_pow, sq_abs, show (2:ℝ)^2 = 4 by norm_num] using
      pow_le_pow_left₀ (by positivity) h₁ 2
  have hx : 0 ≤ 1 - cos (a*k) * chargeCos q k b := by
    apply sub_nonneg.mpr
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans
        (chargeCos_bounds hd hH h0 htr _ _))
  rw [Real.norm_of_nonneg (div_nonneg hx (sq_nonneg _)), div_le_iff₀ (sq_pos_of_pos hD)]
  have hy : cos (a*k) * departure q k b ≤ Dk k^2 * b^2 :=
    (mul_le_of_le_one_left (departure_bounds hd hH h0 htr k b).1 (cos_le_one _)).trans
      (departure_quadratic hd hH h0 htr k b)
  change cos (a*k) * (1 - chargeCos q k b) ≤ _ at hy
  linarith only [hy, Real.one_sub_sq_div_two_le_cos (x := a*k),
    mul_le_mul_of_nonneg_left h₂ (sq_nonneg a)]

/-- The zero in the dispersion is cancelled by the quadratic departure. -/
theorem phase_integrable (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0)
    (a b : ℝ) :
    Integrable (fun k : ℝ => (1 - cos (a*k) * chargeCos q k b) / Dk k^2) brillouin := by
  have hm : Measurable (fun k : ℝ => (1 - cos (a*k) * chargeCos q k b) / Dk k^2) := by
    have hq := (chargeCos_continuous hd hH h0 htr b).measurable
    have hd' := Dk_continuous.measurable
    fun_prop
  apply (integrable_const (2*a^2 + b^2)).mono' hm.aestronglyMeasurable
  exact phase_quotient_bound hd hH h0 htr a b

lemma spectrum_even {f : ℝ → ℝ} (hf : Integrable f) (he : Function.Even f) (ξ : ℝ) :
    spectrum f ξ = Complex.ofReal (∫ p : ℝ, cos (2*π*ξ*p) * f p) := by
  let g := fun p : ℝ => Complex.exp (((-2*π*p*ξ : ℝ) : ℂ) * Complex.I) * f p
  have hg : Integrable g :=
    (hf.ofReal (𝕜 := ℂ)).bdd_mul (c := 1) (by fun_prop)
      (.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
  have hp (p : ℝ) : g (-p) + g p = 2 * Complex.ofReal (cos (2*π*ξ*p) * f p) := by
    unfold g
    rw [he p, show -2*π*(-p)*ξ = 2*π*ξ*p by ring, show -2*π*p*ξ = -(2*π*ξ*p) by ring,
      Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have h := integral_congr_ae (μ := volume) (.of_forall hp)
  rw [integral_add hg.comp_neg hg, integral_neg_eq_self, integral_const_mul,
    integral_complex_ofReal] at h
  rw [spectrum, Real.fourier_real_eq_integral_exp_smul]
  change (∫ p, g p) = _
  linear_combination h/2

private lemma integral_zone {N : ℝ} (hn : 0 < N) (J : ℝ → ℝ)
    (hz : ∀ p : ℝ, π * N^2 < |p| → J p = 0) :
    (∫ p : ℝ, J p) = N^2 * (2*π) * ∫ k, J (N^2*k) ∂brillouin := by
  have he : (∫ k in Icc (-π) π, J (N^2*k)) = ∫ k : ℝ, J (N^2*k) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro k hk
    have hpk : π < |k| := lt_of_not_ge fun h => hk (abs_le.mp h)
    apply hz
    rw [abs_mul, abs_of_pos (sq_pos_of_pos hn), mul_comm π]
    exact mul_lt_mul_of_pos_left hpk (sq_pos_of_pos hn)
  rw [brillouin, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    ← integral_Icc_eq_integral_Ioc, he, Measure.integral_comp_mul_left,
    abs_of_pos (by positivity : (0:ℝ) < (N^2)⁻¹), smul_eq_mul, smul_eq_mul]
  field_simp

/-- Exact transform at finite scale. The frequency argument is in cycles and
the phase uses angular frequency. -/
theorem spectrum_wave (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0)
    {N : ℝ} (hn : 0 < N) (ξ : ℝ) :
    spectrum (wave q N) ξ =
      Complex.ofReal (2*π * (phaseMean q N (2*π*ξ) 1 - phaseMean q N (2*π*ξ) 0)) := by
  let x := 2*π*ξ
  let J := fun p => cos (x*p) * wave q N p
  have hz (p : ℝ) (hp : π * N^2 < |p|) : J p = 0 := by
    simp only [J, wave, ite_eq_right (not_le.mpr hp), mul_zero]
  have hc (k : ℝ) : chargeCos q k 0 = 1 := by
    have h₁ : 0 ≤ 1 - chargeCos q k 0 := (departure_bounds hd hH h0 htr k 0).1
    have h₂ : 1 - chargeCos q k 0 ≤ Dk k^2 * 0^2 := departure_quadratic hd hH h0 htr k 0
    linarith
  have hsub : phaseMean q N x 1 - phaseMean q N x 0 =
      N^2 * ∫ k : ℝ, J (N^2*k) ∂brillouin := by
    rw [phaseMean, phaseMean, one_mul, zero_mul, ← sub_div, ← integral_sub
      (phase_integrable hd hH h0 htr (x*N^2) (N^3)) (phase_integrable hd hH h0 htr (x*N^2) 0),
      ← integral_div, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_brillouin] with k hk
    have hk' := mul_ne_zero (pow_ne_zero 2 hn.ne') hk.1
    have hzk : |N^2*k| ≤ π*N^2 := by
      rw [abs_mul, abs_of_pos (sq_pos_of_pos hn), mul_comm π]
      exact mul_le_mul_of_nonneg_left hk.2 (sq_nonneg N)
    unfold J
    rw [hc, wave_eq_div hd hH h0 htr hn hk' hzk, mul_div_cancel_left₀ _ (pow_ne_zero 2 hn.ne'),
      show departure q k (N^3) = 1 - chargeCos q k (N^3) from rfl, ← mul_assoc x (N^2)]
    field_simp
    ring
  rw [spectrum_even (wave_integrable hH h0 htr N) (wave_even hd hH h0 htr hn),
    integral_zone hn J hz, hsub]
  congr 1
  ring

end Kpz.Profile
