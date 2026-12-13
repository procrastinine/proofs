module

public import Mbl.Limits.LocalSpectrumLimit

/-!
# Spectral bounds for unnormalized thermal probes

A connected thermal spectral measure has total mass equal to the
variance of the observable. Normalization is used only to pass through
the probability-law formulation of the frequency estimates.
-/

@[expose] public section

noncomputable section

namespace Mbl.Limits

open MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace Dynamics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {D : Dynamics E} {x A v : E} {T f R : ℝ}

open Slow

variable {μ : Measure ℝ} {g η C M c B : ℝ} {N : ℕ}

/-- The mean and the mass of the closed interval share a coefficient. -/
structure SlowWindows (D : Dynamics E) (x : E) (η B : ℝ) (μ : Measure ℝ) : Prop where
  time : D.SlowTime x η B
  band : ∀ T : ℝ, 1 ≤ T → B / loss η T ≤ μ.real (Set.Icc (-T⁻¹) T⁻¹)

/-- A probability law of the normalized probe and the corresponding
mass formula for arbitrary measurable windows. -/
theorem normalize_probe (hx : 0 < ‖x‖)
    (h : ∀ t, ⟪x,D.U t x⟫_ℂ = charFun μ t) :
    ∃ ν : ProbabilityMeasure ℝ, D.HasLaw (((‖x‖⁻¹ : ℝ) : ℂ) • x) ν ∧
      ∀ S : Set ℝ, ‖x‖^2 * (ν : Measure ℝ).real S = μ.real S := by
  have he := h 0
  rw [D.zero, charFun_zero, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow] at he
  have hm : (μ Set.univ).toReal = ‖x‖^2 := (Complex.ofReal_injective he).symm
  have hp := ENNReal.toReal_ne_zero.mp (hm.trans_ne (by positivity))
  let ν : ProbabilityMeasure ℝ :=
    ⟨(μ Set.univ)⁻¹ • μ,⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hp.1 hp.2]⟩⟩
  refine ⟨ν, ?_, fun S => ?_⟩
  · intro t
    change _ = charFun ((μ Set.univ)⁻¹ • μ) t
    rw [charFun_apply, integral_smul_measure, ← charFun_apply, ENNReal.toReal_inv,
      hm, Complex.real_smul, ← h, map_smul, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, Complex.ofReal_inv, Complex.ofReal_inv, Complex.ofReal_pow]
    ring
  change ‖x‖^2 * ((μ Set.univ)⁻¹ • μ).real S = _
  rw [measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, hm, mul_inv_cancel_left₀ (by positivity)]
  rfl

variable [CompleteSpace E]

theorem Trials.finite_windows (hk : Calibration g η C N c)
    (hs : D.Trials x g η C N f M) (hμ : ∀ t, ⟪x,D.U t x⟫_ℂ = charFun μ t) :
    D.SlowWindows x η (c * f^(3+η) / M) μ := by
  have ht := hs.slow_time hk
  obtain ⟨ν,hν,he⟩ := normalize_probe ht.probe_pos hμ
  exact ⟨ht,fun _ hT => (hs.band hk hν hT).trans_eq (he _)⟩

variable {H : ℕ → Type*} [∀ i, NormedAddCommGroup (H i)]
    [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
    {F : ∀ i, Dynamics (H i)} {y : ∀ i, H i}

/-- Spectral and time windows survive convergence of complex
correlations between spaces of arbitrary and changing dimensions. -/
theorem Trials.volume_windows (hk : Calibration g η C N c)
    (hs : ∀ i, (F i).Trials (y i) g η C N f M)
    {σ : ℕ → Measure ℝ}
    (hσ : ∀ i t, ⟪y i,(F i).U t (y i)⟫_ℂ = charFun (σ i) t)
    (hμ : ∀ t, ⟪x,D.U t x⟫_ℂ = charFun μ t)
    (h : ∀ t, Tendsto (fun i => ⟪y i,(F i).U t (y i)⟫_ℂ) atTop (𝓝 ⟪x,D.U t x⟫_ℂ)) :
    D.SlowWindows x η (c * f^(3+η) / M) μ := by
  have hr (t : ℝ) : Tendsto (fun i => (F i).autocorrelation (y i) t)
      atTop (𝓝 (D.autocorrelation x t)) :=
    (Complex.continuous_re.tendsto _).comp (h t)
  have hl := SlowTime.volume_limit (fun i => (hs i).probe) hr
    (fun i => (hs i).slow_time hk)
  obtain ⟨ν,hν,he⟩ := normalize_probe hl.probe_pos hμ
  choose κ hκ _ using fun i => normalize_probe ((hs i).slow_time hk).probe_pos (hσ i)
  have hw := Trials.line_windows hk hs hκ hν h
  exact ⟨hl,fun T hT => (hw.2 T hT).trans_eq (he _)⟩

end Dynamics

end Mbl.Limits
