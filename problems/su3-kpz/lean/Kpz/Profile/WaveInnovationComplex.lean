import Kpz.Profile.WaveFlatStrip
import Kpz.Profile.WaveSpectralFactor

/-!
# Conditional square error on the strip

The polynomial identity between a phase and an innovation has no
poles and continues from a countable set of real rapidities. On the
strip the spectral denominator has a uniform lower bound. Thus one
may recover the square error of the complex phase from the conditional
second moment of the innovation.
-/

noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


namespace Innovation

variable {D : ChargeSpectrum q κ} {x : ℝ → Hs d}
  {F : ℝ × Ω → ℂ → ℂ} {r : ℝ}

lemma continuation_balance
    (V : AnalyticVersion (fun t => D.coefficient (x t)) strip)
    (hf : ∀ p, AnalyticOnNhd ℂ (F p) strip)
    (he : ∀ u : ℝ, ∀ᵐ p ∂brillouin ⊗ₘ κ,
      momentumFactor (spectralW r u) (Abel.phase p.1) * (1 - F p u) =
        (1-Abel.phase p.1) * D.coefficient (x u) p) :
    ∀ᵐ p ∂brillouin ⊗ₘ κ, ∀ z ∈ strip,
      momentumFactor (spectralW r z) (Abel.phase p.1) * (1-F p z) =
        (1-Abel.phase p.1) * V.path (z,p) := by
  filter_upwards [V.analytic_path,ae_all_iff.mpr fun u : ℚ => he (u:ℝ),
    ae_all_iff.mpr fun u : ℚ => V.version _ (strip_real u)] with p hv hp hq
  have ha : AnalyticOnNhd ℂ (fun z => momentumFactor (spectralW r z) (Abel.phase p.1)) strip :=
    analyticOnNhd_const.add (analyticOnNhd_const.mul
      ((analyticOnNhd_id.pow 2).add analyticOnNhd_const))
  have hb := ha.mul ((analyticOnNhd_const (v := (1:ℂ))).sub (hf p))
  have hc := (analyticOnNhd_const (v := 1-Abel.phase p.1)).mul hv
  have h := rational_identity hb hc strip_open strip_preconnected (strip_real 0) (fun u _ => ?_)
  · exact fun z hz => h hz
  simp only [Pi.sub_apply]
  rw [← hq u,V.real _ (strip_real _)]
  exact hp u

lemma scalar_error {a b z e : ℂ} (hr : 1 ≤ r) (hz : z ∈ strip) (he : ‖e‖ = 1)
    (h : momentumFactor (spectralW r z) e * (1-a) = (1-e)*b) :
    ‖a-1‖^2 ≤ (49 * ‖1-e‖^2) * ‖b‖^2 := by
  have hs := congrArg norm h
  rw [norm_mul,norm_mul] at hs
  have h₀ : ‖a-1‖ ≤ 7 * ‖1-e‖ * ‖b‖ := by
    rw [norm_sub_rev,mul_assoc,← hs,← mul_assoc]
    exact le_mul_of_one_le_left (norm_nonneg _) (momentumFactor_lower hr hz he)
  exact (pow_le_pow_left₀ (norm_nonneg _) h₀ 2).trans_eq (by ring)

variable [IsMarkovKernel κ]

theorem square_error (hD : Function.Surjective D.transform)
    (hx : ∀ t, x t ∈ D.space)
    (K : StripKernel (fun u v => ⟪x u,x v⟫_ℂ))
    (ho : ∀ (u v : ℝ) (m : ℕ), 0 < m → ⟪x u,Sh (-(m:ℤ)) (x v)⟫_ℂ = 0)
    (hf : ∀ p, AnalyticOnNhd ℂ (F p) strip)
    (hm : ∀ k z, Measurable (fun w => F (k,w) z))
    (hr : 1 ≤ r)
    (he : ∀ u : ℝ, ∀ᵐ p ∂brillouin ⊗ₘ κ,
      momentumFactor (spectralW r u) (Abel.phase p.1) * (1-F p u) =
        (1-Abel.phase p.1) * D.coefficient (x u) p)
    {z : ℂ} (hz : z ∈ strip) :
    ∀ᵐ k ∂brillouin, Integrable (fun w => ‖F (k,w) z - 1‖^2) (κ k) ∧
      ∫ w, ‖F (k,w) z - 1‖^2 ∂κ k ≤ 49 * Dk k ^ 2 * (4 * π * ‖K.K (conj z) z‖) := by
  obtain ⟨V⟩ := K.extend D.coefficient
  have h := continuation_balance V hf he
  filter_upwards [ChargeSpectrum.flat_strip hD hx K V ho hz,
    Measure.ae_ae_of_ae_compProd h] with k hk hv
  have hs : ∀ᵐ w ∂κ k, ‖F (k,w) z - 1‖^2 ≤ 49 * Dk k ^ 2 * ‖V.path (z,k,w)‖^2 := by
    filter_upwards [hv] with w hw
    rw [← Abel.phase_gap]
    exact scalar_error hr hz (Abel.phase_norm k) (hw z hz)
  have hi := hk.1.const_mul (49 * Dk k ^ 2)
  have hi' : Integrable (fun w => ‖F (k,w) z - 1‖^2) (κ k) := by
    refine hi.mono' (((hm k z).sub measurable_const).norm.pow_const _).aestronglyMeasurable ?_
    filter_upwards [hs] with w hw
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hw
  refine ⟨hi',(integral_mono_ae hi' hi hs).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hk.2 (by positivity)

end Innovation
end Kpz.Profile.Cut
