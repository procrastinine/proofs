module

public import Quench.Response.LaboratoryResponse

/-!
# Removing a spectral cutoff

Positive imaginary time in the moving frame damps both null energies.
This makes the spectral measure finite and lets us identify its laboratory
correlation with the regularized continuum correlation at the shifted point.
The cutoff can then be removed on any integrable probe.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Complex
open scoped ContDiff ComplexConjugate

namespace Quench

def damped (μ : Measure Cone) (γ σ : ℝ) : Measure Lab :=
  (μ.withDensity (fun p => ENNReal.ofReal (heat σ σ p))).map (laboratory γ)

variable {μ : Measure Cone} {γ σ : ℝ}

theorem damped_finite (hi : Integrable weight μ) (γ : ℝ) (hσ : 0 < σ) :
    IsFiniteMeasure (damped μ γ σ) := by
  have : IsFiniteMeasure (μ.withDensity (fun p => ENNReal.ofReal (heat σ σ p))) :=
    isFiniteMeasure_withDensity (heat_integrable hi hσ hσ).lintegral_lt_top.ne
  unfold damped
  infer_instance

theorem damped_integral (μ : Measure Cone) (γ σ : ℝ) {f : Lab → ℂ} (hc : Continuous f) :
    (∫ q, f q ∂(damped μ γ σ)) =
      ∫ p, f (laboratory γ p) * (heat σ σ p : ℂ) ∂μ := by
  rw [damped, integral_map (laboratory_continuous _).aemeasurable hc.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (heat_measurable σ σ).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (heat_pos _ _ _).le, real_smul, mul_comm]

theorem damped_limit {f : Lab → ℂ} (hc : Continuous f)
    (hi : Integrable f (μ.map (laboratory γ))) :
    Tendsto (fun σ => ∫ q, f q ∂(damped μ γ σ)) (𝓝[>] 0)
      (𝓝 (∫ q, f q ∂(μ.map (laboratory γ)))) := by
  have hj := hi.comp_measurable (laboratory_continuous _).measurable
  simp only [damped_integral _ _ _ hc,
    integral_map (laboratory_continuous _).aemeasurable hc.aestronglyMeasurable]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hj.norm ?_
  · exact .of_forall fun τ => hj.aestronglyMeasurable.mul
      (continuous_ofReal.measurable.comp (heat_measurable τ τ)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with τ hτ
    refine ae_of_all _ fun p => ?_
    rw [norm_mul, Complex.norm_of_nonneg (heat_pos _ _ _).le]
    exact mul_le_of_le_one_right (norm_nonneg _) (heat_le_one (le_of_lt hτ) p)
  · refine ae_of_all _ fun p => ?_
    have h : Continuous (fun τ => f (laboratory γ p) * (heat τ τ p : ℂ)) := by
      unfold heat
      fun_prop
    simpa [heat] using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))

theorem damped_correlation (μ : Measure Cone) (γ σ X T : ℝ) :
    labCorrelation (damped μ γ σ) (X+γ*T) T = regularized μ σ X T := by
  have hc : Continuous (fun q => labWave q (X+γ*T) T) := by unfold labWave wave; fun_prop
  rw [labCorrelation, damped_integral μ γ σ hc, regularized, correlation, transform]
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  simp only [labWave, laboratory, complexHeat, heat, wave, momentum, ofReal_mul, ofReal_neg,
    ofReal_sub, ofReal_add, ofReal_exp, ← Complex.exp_add]
  congr 1
  ring_nf
  simp only [I_sq]
  ring

theorem damped_response (hμ : Integrable weight μ) (hσ : 0 < σ) (γ X T : ℝ) :
    labResponse (damped μ γ σ) (X+γ*T) T = ↑(response μ σ X T) := by
  have := damped_finite hμ γ hσ
  rw [labResponse_eq, damped_correlation, Complex.sub_conj, response, ofReal_mul,
    ofReal_mul, ofReal_neg, mul_left_comm I, I_mul_I]
  ring

theorem time_interval_bound {s T : ℝ} (h : T ∈ uIcc 0 s) : |T| ≤ |s| := by
  have h' := abs_le.mp (le_refl |s|)
  exact abs_le.mpr ⟨(le_min (neg_nonpos.mpr (abs_nonneg s)) h'.1).trans h.1,
    h.2.trans (max_le (abs_nonneg s) h'.2)⟩

theorem damped_endpoint (hμ : Integrable weight μ) (hσ : 0 < σ)
    {χ : ℝ → ℝ} (hc : Continuous χ) (hk : HasCompactSupport χ) (γ κ s : ℝ)
    {M R : ℝ} (hm : ∀ u ∈ tsupport χ, |u| ≤ M) (hR : M + |γ| * |s| < R) :
    endpoint (damped μ γ σ) χ (κ,s) =
      modeIntegral R (fun p => χ (p.2 + γ*p.1) * response μ σ p.2 p.1) ⟨γ,κ,s⟩ := by
  have := damped_finite hμ γ hσ
  rw [endpoint_response hc hk, modeIntegral]
  apply intervalIntegral.integral_congr
  intro T hT
  dsimp only
  rw [← integral_add_right_eq_self _ (γ*T)]
  simp only [damped_response hμ hσ, planeWave, ofReal_mul, mul_assoc]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro X hX
  have hp : χ (X+γ*T) = 0 := by
    by_contra he
    have hz : |X| < R := by
      calc
        _ = |X+γ*T - γ*T| := by rw [add_sub_cancel_right]
        _ ≤ |X+γ*T| + |γ*T| := abs_sub _ _
        _ ≤ M + |γ| * |s| := by
          rw [abs_mul]
          exact add_le_add (hm _ (subset_closure he))
            (mul_le_mul_of_nonneg_left (time_interval_bound hT) (abs_nonneg γ))
        _ < _ := hR
    exact hX (abs_lt.mp hz)
  simp [hp]

end Quench
end
