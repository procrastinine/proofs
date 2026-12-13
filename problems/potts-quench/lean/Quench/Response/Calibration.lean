module

public import Quench.Response.Laplace

/-!
# Discrete calibration in different moving frames

For a fixed boost c the measured energy is c a + b/c. We prove that a countable set
of heat readings on any strictly positive arithmetic progression fixes its law.
With the spacelike front, the readings then fix the whole joint spectrum. The clocks
and the overall normalization of two experiments may be different.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory Topology
open scoped NNReal ENNReal

namespace Quench

def damping (r : ℝ) (e : ℝ≥0) := Real.exp (-r * (e : ℝ))

def frameEnergy (c : ℝ) (p : Cone) : ℝ≥0 :=
  (c * (p.1 : ℝ) + (p.2 : ℝ) / c).toNNReal

def autocorrelation (μ : Measure Cone) (c r : ℝ) : ℝ := laplace μ (r * c) (r / c)

theorem damping_measurable (r : ℝ) : Measurable (damping r) := by
  unfold damping
  fun_prop

theorem frameEnergy_measurable (c : ℝ) : Measurable (frameEnergy c) := by
  unfold frameEnergy
  fun_prop

theorem damping_frame {c : ℝ} (hc : 0 < c) (r : ℝ) (p : Cone) :
    damping r (frameEnergy c p) = heat (r * c) (r / c) p := by
  unfold damping frameEnergy heat
  rw [Real.coe_toNNReal _ (by positivity), ← Real.exp_add]
  congr 1
  ring

theorem damping_integrable {μ : Measure Cone} (hμ : Integrable weight μ)
    {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    Integrable (damping r) (μ.map (frameEnergy c)) := by
  rw [integrable_map_measure (damping_measurable _).aestronglyMeasurable
    (frameEnergy_measurable _).aemeasurable]
  simpa only [Function.comp_def, damping_frame hc] using
    heat_integrable hμ (mul_pos hr hc) (div_pos hr hc)

theorem autocorrelation_map (μ : Measure Cone) {c : ℝ} (hc : 0 < c) (r : ℝ) :
    (∫ e, damping r e ∂(μ.map (frameEnergy c))) = autocorrelation μ c r := by
  rw [integral_map (frameEnergy_measurable _).aemeasurable
    (damping_measurable _).aestronglyMeasurable]
  simp only [damping_frame hc, autocorrelation, laplace]

/-- No decay of the unweighted measure is required besides finiteness after damping
at the first measured time. -/
theorem damping_ext {ρ σ : Measure ℝ≥0} {a d : ℝ} (hd : 0 < d)
    (hi : Integrable (damping a) ρ) (hj : Integrable (damping a) σ)
    (he : ∀ k : ℕ, ∫ e, damping (a + k * d) e ∂ρ = ∫ e, damping (a + k * d) e ∂σ) :
    ρ = σ := by
  have hc : Continuous (damping d) := by unfold damping; fun_prop
  have hb (e : ℝ≥0) : damping d e ∈ Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) e.coe_nonneg)⟩
  let F := unitTest (damping d) hc hb
  apply weighted_moments_ext (damping_measurable _) (fun _ => Real.exp_pos _) hi hj F F
  · intro x y hx _
    change Real.exp (-d * (x : ℝ)) = Real.exp (-d * (y : ℝ)) at hx
    exact NNReal.coe_injective (mul_left_cancel₀ (neg_ne_zero.mpr hd.ne')
      (Real.exp_injective hx))
  · intro m n
    have h (e : ℝ≥0) : damping a e * (F e ^ m * F e ^ n) =
        damping (a + ↑(m + n) * d) e := by
      rw [← pow_add]
      simp only [F, unitTest_apply, damping, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    simp only [h]
    exact he (m + n)

variable {μ ν : Measure Cone}

/-- The measured energy law is determined by the indicated discrete readings. -/
theorem frameEnergy_ext (hμ : Integrable weight μ) (hν : Integrable weight ν)
    {c e a d : ℝ} (hc : 0 < c) (he : 0 < e) (ha : 0 < a) (hd : 0 < d)
    (hm : ∀ k : ℕ, autocorrelation μ c (a + k * d) = autocorrelation ν e (a + k * d)) :
    μ.map (frameEnergy c) = ν.map (frameEnergy e) := by
  apply damping_ext hd (damping_integrable hμ hc ha) (damping_integrable hν he ha)
  intro k
  rw [autocorrelation_map μ hc, autocorrelation_map ν he]
  exact hm k

theorem Front.autocorrelation_eq (hf : Front μ) (hμ : Integrable weight μ)
    {c : ℝ} (hc : 0 < c) (r : ℝ) :
    autocorrelation μ c r = laplace μ r r := by
  rw [autocorrelation, ← laplace_boost μ hc, hf.boostInvariant hμ c hc]

theorem Front.smul (hf : Front μ) (k : ℝ≥0∞) : Front (k • μ) := by
  intro d hd z hr hz
  simp only [reading, integral_smul_measure]
  exact congrArg (fun y => k.toReal • y) (hf d hd z hr hz)

/-- Calibration in any two moving frames implies equality of the full spectral measures. -/
theorem discrete_universality (hμ : Integrable weight μ) (hν : Integrable weight ν)
    (hf : Front μ) (hg : Front ν)
    {c e a d : ℝ} (hc : 0 < c) (he : 0 < e) (ha : 0 < a) (hd : 0 < d)
    (hm : ∀ k : ℕ, autocorrelation μ c (a + k * d) = autocorrelation ν e (a + k * d)) :
    μ = ν := by
  have eq := frameEnergy_ext hμ hν hc he ha hd hm
  apply spectral_universality hμ hν hf hg
  intro r _
  rw [← hf.autocorrelation_eq hμ hc, ← hg.autocorrelation_eq hν he,
    ← autocorrelation_map μ hc, ← autocorrelation_map ν he, eq]

theorem autocorrelation_smul (ν : Measure Cone) (r c t : ℝ) (hr : 0 ≤ r) :
    autocorrelation (ENNReal.ofReal r • ν) c t = r * autocorrelation ν c t := by
  rw [autocorrelation, laplace, integral_smul_measure, ENNReal.toReal_ofReal hr]
  rfl

/-- Different microscopic amplitudes are allowed. The same factor relates every
spectral observable, independently of momentum, frequency and test profile. -/
theorem calibrated_spectrum (hμ : Integrable weight μ) (hν : Integrable weight ν)
    (hf : Front μ) (hg : Front ν)
    {c e a d r : ℝ} (hc : 0 < c) (he : 0 < e) (ha : 0 < a) (hd : 0 < d) (hr : 0 ≤ r)
    (hm : ∀ k : ℕ, autocorrelation μ c (a + k * d) = r * autocorrelation ν e (a + k * d)) :
    μ = ENNReal.ofReal r • ν := by
  apply discrete_universality hμ (hν.smul_measure ENNReal.ofReal_ne_top)
    hf (hg.smul _) hc he ha hd
  intro k
  rw [autocorrelation_smul ν r e _ hr]
  exact hm k

/-- A drift γ with magnitude less than one changes the time unit by √(1-γ²). -/
theorem drift_clock {γ : ℝ} (hγ : |γ| < 1) (μ : Measure Cone) (t : ℝ) :
    laplace μ (t * (1 + γ)) (t * (1 - γ)) =
      autocorrelation μ ((1 + γ) / Real.sqrt (1 - γ ^ 2))
        (t * Real.sqrt (1 - γ ^ 2)) := by
  have h1 : 0 < 1 + γ := by linarith [(abs_lt.mp hγ).1]
  have h2 : 0 < 1 - γ := by linarith [(abs_lt.mp hγ).2]
  have h3 : 0 < 1 - γ ^ 2 := by nlinarith [mul_pos h1 h2]
  have h4 := Real.sqrt_pos.mpr h3
  have h5 := Real.sq_sqrt h3.le
  rw [autocorrelation]
  congr 1
  · field_simp
  · field_simp
    rw [h5]
    ring

end Quench
end
