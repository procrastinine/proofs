module

public import Mbl.Limits.LocalSpectrumLine
public import Mbl.Limits.Window

/-!
# Closed spectral windows in the thermodynamic limit

Both the Hilbert spaces and the masses of the spectral measures may
vary with volume. Normalizing the scalar laws gives weak convergence
from convergence of the complex correlations. The closed-window
estimate then follows even if the limit has atoms at the endpoints.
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

variable {ν : ProbabilityMeasure ℝ}

private lemma law_ratio
    (h : D.HasLaw (((‖x‖⁻¹ : ℝ) : ℂ) • x) ν) (t : ℝ) :
    charFun (ν : Measure ℝ) t = ⟪x,D.U t x⟫_ℂ / ((‖x‖^2 : ℝ) : ℂ) := by
  rw [← h t, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    Complex.ofReal_inv, Complex.ofReal_pow]
  ring

lemma autocorrelation_zero (D : Dynamics E) (x : E) : D.autocorrelation x 0 = ‖x‖^2 := by
  rw [autocorrelation, D.zero, inner_self_eq_norm_sq_to_K]
  change ((‖x‖ : ℂ)^2).re = _
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

variable {H : ℕ → Type*} [∀ i, NormedAddCommGroup (H i)]
    [∀ i, InnerProductSpace ℂ (H i)]
    {F : ∀ i, Dynamics (H i)} {y : ∀ i, H i}

variable {μ : ℕ → ProbabilityMeasure ℝ}

/-- Closed-window weights are upper semicontinuous for varying
volumes, including the normalizing factor of each probe. -/
theorem closed_window_limit
    (hμ : ∀ i, (F i).HasLaw (((‖y i‖⁻¹ : ℝ) : ℂ) • y i) (μ i))
    (hν : D.HasLaw (((‖x‖⁻¹ : ℝ) : ℂ) • x) ν) (hx : 0 < ‖x‖)
    (h : ∀ t, Tendsto (fun i => ⟪y i,(F i).U t (y i)⟫_ℂ) atTop (𝓝 ⟪x,D.U t x⟫_ℂ))
    {S : Set ℝ} (hS : IsClosed S) {L : ℝ}
    (hL : ∀ i, L ≤ ‖y i‖^2 * (μ i : Measure ℝ).real S) :
    L ≤ ‖x‖^2 * (ν : Measure ℝ).real S := by
  have hm : Tendsto (fun i => (F i).autocorrelation (y i) 0)
      atTop (𝓝 (D.autocorrelation x 0)) :=
    (Complex.continuous_re.tendsto _).comp (h 0)
  simp_rw [autocorrelation_zero] at hm
  have hw : Tendsto μ atTop (𝓝 ν) := by
    apply ProbabilityMeasure.tendsto_of_tendsto_charFun
    intro t
    simp_rw [fun i => law_ratio (hμ i) t,law_ratio hν t]
    exact (h t).div hm.ofReal (Complex.ofReal_ne_zero.mpr (by positivity))
  rw [mul_comm, ← div_le_iff₀ (by positivity : 0 < ‖x‖^2)]
  refine le_trans ?_ (weak_closed hw hS)
  apply le_limsup_of_le (isBoundedUnder_of_eventually_le
    (Eventually.of_forall fun _ => measureReal_le_one))
  intro b hb
  rw [div_le_iff₀ (by positivity : 0 < ‖x‖^2)]
  apply ge_of_tendsto (hm.const_mul b)
  filter_upwards [hb] with i hi
  exact (hL i).trans ((mul_le_mul_of_nonneg_left hi (sq_nonneg _)).trans_eq (mul_comm _ _))

variable [CompleteSpace E] [∀ i, CompleteSpace (H i)] {g η C M c : ℝ} {N : ℕ}

/-- The deterministic local spectrum bound on the line. The scale
constant is exactly the one used at finite volume. -/
theorem Trials.line_windows (hk : Calibration g η C N c)
    (hs : ∀ i, (F i).Trials (y i) g η C N f M)
    (hμ : ∀ i, (F i).HasLaw (((‖y i‖⁻¹ : ℝ) : ℂ) • y i) (μ i))
    (hν : D.HasLaw (((‖x‖⁻¹ : ℝ) : ℂ) • x) ν)
    (h : ∀ t, Tendsto (fun i => ⟪y i,(F i).U t (y i)⟫_ℂ) atTop (𝓝 ⟪x,D.U t x⟫_ℂ)) :
    D.SlowTime x η (c * f^(3+η) / M) ∧ ∀ T : ℝ, 1 ≤ T →
      (c * f^(3+η) / M) / loss η T ≤
        ‖x‖^2 * (ν : Measure ℝ).real (Set.Icc (-T⁻¹) T⁻¹) := by
  have hr (t : ℝ) : Tendsto (fun i => (F i).autocorrelation (y i) t)
      atTop (𝓝 (D.autocorrelation x t)) :=
    (Complex.continuous_re.tendsto _).comp (h t)
  have hl := SlowTime.volume_limit (fun i => (hs i).probe) hr
    (fun i => (hs i).slow_time hk)
  exact ⟨hl, fun _ hT => closed_window_limit hμ hν hl.probe_pos h isClosed_Icc
    (fun i => (hs i).band hk (hμ i) hT)⟩

end Dynamics

end Mbl.Limits
