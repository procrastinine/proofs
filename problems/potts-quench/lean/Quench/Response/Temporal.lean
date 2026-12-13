module

public import Quench.Response.Tails

/-!
# The temporal measurement at finite scales

The heat measurements control the entire energy marginal. For the corresponding
joint spectrum the excitation test is needed on the full momentum range at bounded
energy. This excludes loss of soft spectral mass at momenta tending to infinity.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory Topology
open scoped NNReal ENNReal

namespace Quench

/-- Here t is measured in scaled time units. The total-mass bound controls the
frequencies above the scale probed at t = 1 / R. -/
structure HeatBounds (ν : ℕ → Measure Lab) (R : ℕ → ℝ) (C b : ℝ) : Prop where
  scale : ∀ n, 1 ≤ R n
  constant : 0 ≤ C
  exponent : 0 ≤ b
  total : ∀ n, ν n univ ≤ ENNReal.ofReal (C * R n ^ b)
  heat : ∀ n t, (R n)⁻¹ ≤ t → t ≤ 1 → (∫ q, heatProbe t q ∂(ν n)) ≤ C * (1/t)^b

def SoftThreshold (ν : ℕ → Measure Lab) (γ : ℝ) : Prop :=
  ∀ M ε : ℝ, 0 < M → 0 < ε → Tendsto
    (fun n => ν n {q | |q.2| ≤ M ∧ q.2 - γ*q.1 < |q.1| - ε}) atTop (𝓝 0)

variable {ν : ℕ → Measure Lab} {R : ℕ → ℝ} {γ C b : ℝ}

theorem SoftThreshold.threshold (ht : SoftThreshold ν γ) : Threshold ν atTop γ := by
  intro M ε hM hε
  apply ENNReal.tendsto_nhds_zero.mpr
  intro δ hδ
  filter_upwards [ENNReal.tendsto_nhds_zero.mp (ht _ _ hM hε) δ hδ] with i hi
  refine le_trans (measure_mono ?_) hi
  exact fun _ h => ⟨h.2.1.le,h.2.2⟩

theorem SoftThreshold.momentum_tail (ht : SoftThreshold ν γ) (hγ : |γ| < 1)
    {w : Lab → ℝ} (hw : LabWeight w)
    (h : VanishingTails (fun n => weighted w (ν n)) Prod.snd) :
    VanishingTails (fun n => weighted w (ν n)) Prod.fst := by
  intro ε hε
  obtain ⟨M,hM,hM'⟩ := h (ε/2) (half_pos hε)
  have hp := sub_pos.mpr hγ
  let P := (M+2)/(1-|γ|)
  have hP : 1 ≤ P := by unfold P; rw [le_div_iff₀ hp]; linarith [abs_nonneg γ]
  let S := {q : Lab | |q.2| ≤ M ∧ q.2 - γ*q.1 < |q.1| - 1}
  have he : ∀ᶠ i in atTop, ν i S ≤ ENNReal.ofReal (ε/2) :=
    ENNReal.tendsto_nhds_zero.mp (ht M 1 (by linarith) one_pos) _
      (ENNReal.ofReal_pos.mpr (half_pos hε))
  refine ⟨P, hP, ?_⟩
  have hsub : outer Prod.fst P ⊆ outer Prod.snd M ∪ S := by
    intro q hq
    by_cases hc : M ≤ |q.2|
    · exact Or.inl hc
    have hq' := (div_le_iff₀ hp).mp (show (M+2)/(1-|γ|) ≤ |q.1| from hq)
    have hg := neg_le_abs (γ * q.1)
    rw [abs_mul] at hg
    exact Or.inr ⟨le_of_not_ge hc, by linarith [le_abs_self q.2]⟩
  filter_upwards [hM', he] with i hi hj
  have hle : weighted w (ν i) ≤ ν i := by
    have hu : weighted w (ν i) ≤ (ν i).withDensity (fun _ => 1) :=
      withDensity_mono (ae_of_all _ fun q => by simpa using ENNReal.ofReal_le_ofReal (hw.upper q))
    rwa [withDensity_const, one_smul] at hu
  refine ((measure_mono hsub).trans (measure_union_le _ _)).trans
    ((add_le_add hi ((hle S).trans hj)).trans_eq ?_)
  rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

theorem HeatBounds.growth [∀ n, IsFiniteMeasure (ν n)] (h : HeatBounds ν R C b) :
    MarginalGrowth ν Prod.snd (Real.exp 1 * C) b := by
  intro i M hM
  have hC := h.constant
  have hp : 0 < M := by linarith
  by_cases hR : M ≤ R i
  · let S := {q : Lab | |q.2| ≤ M}
    have hS : MeasurableSet S := measurableSet_le continuous_snd.abs.measurable measurable_const
    have hheat := h.heat i M⁻¹ (inv_anti₀ hp hR) (inv_le_one_of_one_le₀ hM)
    rw [one_div, inv_inv] at hheat
    have hi : Integrable (heatProbe M⁻¹) (ν i) :=
      (heatProbe_controlled (w := timeWeight) le_rfl (inv_pos.mpr hp)).integrable
        (timeWeight_labWeight.integrable_finite _)
    have h₁ : (ν i).real S * Real.exp (-1) ≤ C * M ^ b := by
      calc
        _ = ∫ _ in S, Real.exp (-1) ∂(ν i) := (setIntegral_const _).symm
        _ ≤ ∫ q in S, heatProbe M⁻¹ q ∂(ν i) := by
          apply setIntegral_mono_on (integrable_const _) hi.integrableOn hS
          intro q hq
          unfold heatProbe
          apply Real.exp_le_exp.mpr
          rw [neg_mul, neg_le_neg_iff, inv_mul_le_iff₀ hp, mul_one]
          exact hq
        _ ≤ ∫ q, heatProbe M⁻¹ q ∂(ν i) := setIntegral_le_integral hi
          (ae_of_all _ fun _ => (Real.exp_pos _).le)
        _ ≤ _ := hheat
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h₁
    apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mpr
    exact h₁.trans_eq (by ring)
  · refine (measure_mono (subset_univ _)).trans ((h.total i).trans
      (ENNReal.ofReal_le_ofReal ?_))
    have h₁ : C ≤ Real.exp 1 * C := le_mul_of_one_le_left hC (Real.one_le_exp_iff.mpr zero_le_one)
    have h₂ := Real.rpow_le_rpow (zero_le_one.trans (h.scale i)) (le_of_not_ge hR) h.exponent
    exact mul_le_mul h₁ h₂ (Real.rpow_nonneg (zero_le_one.trans (h.scale i)) _) (by positivity)

theorem HeatBounds.tight [∀ n, IsFiniteMeasure (ν n)] (h : HeatBounds ν R C b) (hb : b < 2)
    (ht : SoftThreshold ν γ) (hγ : |γ| < 1) :
    TightFamily (fun n => tilt timeWeight (ν n)
      (timeWeight_labWeight.integrable_finite (ν n))) := by
  have hp := mul_nonneg (Real.exp_pos 1).le h.constant
  exact h.growth.temporal_tight hp hb (ht.momentum_tail hγ timeWeight_labWeight
    (h.growth.vanishing continuous_snd hp hb))

/-- No tightness or prior existence of a scaling limit is assumed. The temporal
bound and the threshold force compactness, while the front and discrete calibration
identify the unique joint limit. -/
theorem temporal_spectral_limit [∀ n, IsFiniteMeasure (ν n)]
    (h : HeatBounds ν R C b) (hb : b < 2) (ht : SoftThreshold ν γ) (hγ : |γ| < 1)
    (hf : LimitingFront ν atTop γ) {x A a d : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hx : 0 < x) (hx' : x < 2) (hA : 0 ≤ A)
    (hm : TimeSamples ν atTop a d (fun t => A * ((1-γ^2) ^ (-x) * t ^ (-2*x)))) :
    WeightedLimit ν atTop timeWeight (continuum γ x A) :=
  temporal_power_scaling ht.threshold hf timeWeight_labWeight le_rfl hγ
    (fun i => timeWeight_labWeight.integrable_finite (ν i)) (h.tight hb ht hγ)
    ha hd hx hx' hA hm

end Quench
end
