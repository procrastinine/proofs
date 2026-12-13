module

public import Quench.Response.Spatial
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.Topology.Ultrafilter

/-!
# Compactness with a spectral weight

An unbounded total mass need not prevent convergence. A strictly positive continuous
weight turns each spectrum into a finite measure without losing any part of the
spectrum. Weak convergence then tests every continuous function dominated by a
constant times the weight.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory Topology
open scoped NNReal ENNReal

namespace Quench

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
variable {ι : Type*} {l : Filter ι} {w : Ω → ℝ}

/-- A strictly positive weight can be divided out at every spectral point. -/
structure PositiveWeight (w : Ω → ℝ) : Prop where
  continuous : Continuous w
  pos : ∀ x, 0 < w x

structure Controlled {E : Type*} [NormedAddCommGroup E] (w : Ω → ℝ) (f : Ω → E) : Prop where
  continuous : Continuous f
  bound : ∃ C : ℝ, ∀ p, ‖f p‖ ≤ C * w p

def tilt (w : Ω → ℝ) (ν : Measure Ω) (hi : Integrable w ν) : FiniteMeasure Ω :=
  ⟨ν.withDensity (fun x => ENNReal.ofReal (w x)), isFiniteMeasure_withDensity hi.lintegral_lt_top.ne⟩

def untilt (w : Ω → ℝ) (ρ : FiniteMeasure Ω) : Measure Ω :=
  (ρ : Measure Ω).withDensity (fun x => (ENNReal.ofReal (w x))⁻¹)

theorem PositiveWeight.untilt_tilt (hw : PositiveWeight w) {ν : Measure Ω} (hi : Integrable w ν) :
    untilt w (tilt w ν hi) = ν :=
  withDensity_inv_same hw.continuous.measurable.ennreal_ofReal
    (ae_of_all _ fun p => (ENNReal.ofReal_pos.mpr (hw.pos p)).ne')
    (ae_of_all _ fun _ => ENNReal.ofReal_ne_top)

omit [MeasurableSpace Ω] [BorelSpace Ω] in
theorem PositiveWeight.reciprocal (hw : PositiveWeight w) (p : Ω) :
    (ENNReal.ofReal (w p))⁻¹ < ∞ :=
  ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (hw.pos p))

theorem PositiveWeight.reciprocal_measurable (hw : PositiveWeight w) :
    Measurable (fun p => (ENNReal.ofReal (w p))⁻¹) :=
  hw.continuous.measurable.ennreal_ofReal.inv

theorem PositiveWeight.untilt_integrable (hw : PositiveWeight w) (ρ : FiniteMeasure Ω) :
    Integrable w (untilt w ρ) := by
  rw [untilt, integrable_withDensity_iff_integrable_smul'
    hw.reciprocal_measurable (ae_of_all _ hw.reciprocal)]
  simpa only [ENNReal.toReal_inv, ENNReal.toReal_ofReal (hw.pos _).le, smul_eq_mul,
    inv_mul_cancel₀ (hw.pos _).ne'] using (integrable_const (μ := (ρ : Measure Ω)) (1:ℝ))

theorem PositiveWeight.tilt_untilt (hw : PositiveWeight w) (ρ : FiniteMeasure Ω) :
    tilt w (untilt w ρ) (hw.untilt_integrable ρ) = ρ := by
  apply FiniteMeasure.toMeasure_injective
  have h := withDensity_inv_same (μ := (ρ : Measure Ω)) hw.reciprocal_measurable
    (ae_of_all _ fun _ => ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
    (ae_of_all _ fun p => (hw.reciprocal p).ne)
  simp only [inv_inv] at h
  exact h

theorem PositiveWeight.untilt_injective (hw : PositiveWeight w) :
    Function.Injective (untilt w) := by
  intro ρ σ he
  apply FiniteMeasure.toMeasure_injective
  exact (congrArg FiniteMeasure.toMeasure (hw.tilt_untilt ρ)).symm.trans
    ((congrArg (fun ν : Measure Ω => ν.withDensity (fun x => ENNReal.ofReal (w x))) he).trans
      (congrArg FiniteMeasure.toMeasure (hw.tilt_untilt σ)))

theorem Controlled.integrable {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E] {f : Ω → E}
    (hf : Controlled w f) {ν : Measure Ω} (hi : Integrable w ν) : Integrable f ν := by
  obtain ⟨C, hC⟩ := hf.bound
  exact (hi.const_mul C).mono' hf.continuous.aestronglyMeasurable (ae_of_all _ hC)

theorem integral_untilt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hw : PositiveWeight w) (f : Ω → E) (ρ : FiniteMeasure Ω) :
    (∫ p, f p ∂(untilt w ρ)) = ∫ p, (w p)⁻¹ • f p ∂(ρ : Measure Ω) := by
  rw [untilt, integral_withDensity_eq_integral_toReal_smul
    hw.reciprocal_measurable (ae_of_all _ hw.reciprocal)]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofReal (hw.pos _).le]

theorem Controlled.tendsto {𝕜 : Type*} [RCLike 𝕜] {f : Ω → 𝕜}
    (hf : Controlled w f) (hw : PositiveWeight w)
    {ρ : ι → FiniteMeasure Ω} {σ : FiniteMeasure Ω} (h : Tendsto ρ l (𝓝 σ)) :
    Tendsto (fun i => ∫ p, f p ∂(untilt w (ρ i))) l (𝓝 (∫ p, f p ∂(untilt w σ))) := by
  obtain ⟨C, hC⟩ := hf.bound
  have hc : Continuous (fun p => (w p)⁻¹ • f p) :=
    (hw.continuous.inv₀ (fun p => (hw.pos p).ne')).smul hf.continuous
  have hb (p : Ω) : ‖(w p)⁻¹ • f p‖ ≤ C := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hw.pos p).le), inv_mul_le_iff₀ (hw.pos p),
      mul_comm]
    exact hC p
  simp only [integral_untilt hw]
  exact (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto 𝕜).mp h
    (BoundedContinuousFunction.ofNormedAddCommGroup _ hc C hb)

theorem Controlled.tendsto_of_tilt {𝕜 : Type*} [RCLike 𝕜] {f : Ω → 𝕜}
    (hf : Controlled w f) (hw : PositiveWeight w) {ν : ι → Measure Ω}
    (hi : ∀ i, Integrable w (ν i)) {σ : FiniteMeasure Ω}
    (h : Tendsto (fun i => tilt w (ν i) (hi i)) l (𝓝 σ)) :
    Tendsto (fun i => ∫ p, f p ∂(ν i)) l (𝓝 (∫ p, f p ∂(untilt w σ))) := by
  simpa only [hw.untilt_tilt] using hf.tendsto hw h

/-- Uniform bounds on total mass and on mass outside compact sets. -/
structure TightFamily (ρ : ι → FiniteMeasure Ω) : Prop where
  bounded : ∃ C, ∀ i, (ρ i).mass ≤ C
  tight : ∀ ε : ℝ≥0, 0 < ε → ∃ K : Set Ω, IsCompact K ∧ ∀ i, ρ i Kᶜ ≤ ε

variable [T2Space Ω] [NormalSpace Ω]

theorem TightFamily.compact {ρ : ι → FiniteMeasure Ω} (h : TightFamily ρ) :
    ∃ S : Set (FiniteMeasure Ω), IsCompact S ∧ ∀ i, ρ i ∈ S := by
  let u := fun n : ℕ => (1 : ℝ≥0) / (n+1)
  have hu : Tendsto u atTop (𝓝 0) := by
    apply NNReal.tendsto_coe.mp
    simpa only [u, NNReal.coe_div, NNReal.coe_one, NNReal.coe_add, NNReal.coe_natCast,
      NNReal.coe_zero] using tendsto_one_div_add_atTop_nhds_zero_nat
  choose K hK he using fun n => h.tight (u n) (by unfold u; positivity)
  obtain ⟨C, hC⟩ := h.bounded
  exact ⟨_, isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le C hu hK
    (Or.inl inferInstance), fun i => ⟨hC i, fun n => he n i⟩⟩

/-- A unique possible spectrum after removal of the weight determines all limits. -/
theorem TightFamily.converges {ρ : ι → FiniteMeasure Ω} (h : TightFamily ρ)
    (hw : PositiveWeight w) {ν : Measure Ω}
    (hu : ∀ (l' : Filter ι) [l'.NeBot], l' ≤ l → ∀ σ, Tendsto ρ l' (𝓝 σ) → untilt w σ = ν)
    [l.NeBot] :
    ∃ σ, Tendsto ρ l (𝓝 σ) ∧ untilt w σ = ν := by
  obtain ⟨S, hS, hm⟩ := h.compact
  have he (σ) (hc : MapClusterPt σ l ρ) : untilt w σ = ν := by
    obtain ⟨U, hU, hρ⟩ := mapClusterPt_iff_ultrafilter.mp hc
    exact hu U hU _ hρ
  have hit : ∀ᶠ i in l, ρ i ∈ S := .of_forall hm
  obtain ⟨σ, _, hc⟩ := hS.exists_mapClusterPt_of_frequently hit.frequently
  exact ⟨σ, hS.tendsto_nhds_of_unique_mapClusterPt (.of_forall hm)
    (fun τ _ ht => hw.untilt_injective ((he τ ht).trans (he σ hc).symm)), he σ hc⟩

end Quench
end
