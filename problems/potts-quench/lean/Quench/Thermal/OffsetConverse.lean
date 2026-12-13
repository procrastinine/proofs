module

public import Quench.Thermal.TransferCriterion

/-!
# A sharp converse and a test using only the transfer

The product law forces the spatial pair up to a constant, which
the total mass fixes. This argument uses no midpoint moment
assumption when the front is tested directly. Conversely every
thermal profile has the exact lower tower, a sharp threshold and
a sufficiently small counting exponent for the given offset gap.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped Real

namespace Quench.Thermal

open Complex Quench.Tower

variable {ν : ℕ → Measure Lab} {σ : ℕ → ℝ → FiniteMeasure ℝ}
    {N : ℕ → ℝ} {A c b r : ℝ} {ρ : ℕ → Measure Transfer}
    {τ : Measure Transfer} {μ : Measure Lab} {o : Offsets} {C : ℝ → ℝ → ℝ}

theorem TransferGrowth.wave_integrable (h : TransferGrowth τ b)
    (hr : 0 < r) (θ : ℝ) : Integrable (transferWave θ r) τ :=
  (h.integrable _ hr).mono' (transferWave_measurable _ _).aestronglyMeasurable
    (ae_of_all _ fun _ => (transferWave_norm _ _ _).le)

theorem lower_series (o : Offsets) (hr : 0 < r) (θ : ℝ) :
    HasSum (fun i => seriesMass (2*o.α) i * (transferWave θ r (level o.α i)).re)
      (normalized (2*o.α) r θ) := by
  have hh := (transfer_series (offset_range o).1 hr θ).map reCLM reCLM.continuous
  rw [mul_div_cancel_left₀ _ two_ne_zero] at hh
  simpa [Function.comp_def,mul_re] using hh

theorem lower_mass (o : Offsets) (i : ℕ × ℕ) :
    o.coeffs i.1 * o.coeffs i.2 =
      (Real.Gamma (2*o.α)^2 * intensity (2*o.α)) * seriesMass (2*o.α) i := by
  have hx := offset_range o
  have hG := Real.Gamma_pos_of_pos hx.1
  have hi := intensity_pos hx.1 hx.2
  unfold Offsets.coeffs seriesMass chiralCoeff
  field_simp

/-- Before normalizing the susceptibility the pair has one free scale. -/
theorem TransferGrowth.offset_wave (h : TransferGrowth τ b) (ht : TwoOffsets τ o)
    (hw : ProductLaw o (levelMass τ o.α) (levelMass τ o.β)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ r : ℝ, 0 < r → ∀ θ : ℝ,
      (spatial τ θ r).re = D * normalized (2*o.α) r θ := by
  obtain ⟨he,K,hK,hk⟩ := hw
  have hx := offset_range o
  let D := K*(Real.Gamma (2*o.α)^2 * intensity (2*o.α))
  have hI := intensity_pos hx.1 hx.2
  refine ⟨D,by unfold D; positivity,fun r hr θ => ?_⟩
  let F (p : Transfer) := (transferWave θ r p).re
  have hi := h.wave_integrable hr θ
  have hu : (∫ p, F p ∂τ) = (spatial τ θ r).re := integral_re hi
  have hl : layerSum τ o.β F = 0 := by simp [layerSum,layer,he]
  rw [← hu,ht.integral (show Integrable F τ from hi.re),hl,add_zero]
  refine HasSum.tsum_eq ((lower_series o hr θ).mul_left D |>.congr_fun fun i => ?_)
  rw [layer,hk,mul_assoc K (o.coeffs _),lower_mass o i]
  unfold D F
  ring

theorem CylinderSpectrum.offset_fixed (h : CylinderSpectrum τ μ C b) (ht : TwoOffsets τ o)
    (hw : ProductLaw o (levelMass τ o.α) (levelMass τ o.β)) :
    Agree C (normalized (2*o.α)) := by
  obtain ⟨D,_,hd⟩ := h.growth.offset_wave ht hw
  have hx := offset_range o
  refine h.regular.of_scaled (A := D) hx.1 hx.2 h.mass fun r hr θ hθ => ?_
  rw [← hd r hr θ,h.transfer θ hθ r hr,ofReal_re]

theorem exactTransfer_sparse (o : Offsets) : SparseOffsets (exactTransfer (2*o.α)) o := by
  have hx := offset_range o
  refine ⟨?_,2*(2*o.α),?_,(exactTransfer_growth hx.1 hx.2).count⟩
  · filter_upwards [exactTransfer_threshold hx.1] with p hp
    exact ⟨by linarith [hp.1,o.positive,o.upper],Or.inl hp.2⟩
  rw [Offsets.p,Offsets.B,lt_min_iff]
  constructor <;> linarith [o.gap,o.upper]

theorem CylinderSpectrum.sparse_iff (h : CylinderSpectrum τ μ C b) (o : Offsets) (hb : b < 2) :
    Agree C (normalized (2*o.α)) ↔ SparseOffsets τ o ∧ AngularFront τ := by
  have hx := offset_range o
  refine ⟨fun ha => ⟨?_,h.angular_front (h.midpoint.momentum hx.1 h.energy ha) hb⟩,
    fun ⟨ho,hf⟩ => h.offset_fixed ho.1 (ho.product h.growth hb h.transfer hf)⟩
  rw [(h.exact_iff hx.1 hx.2).mp ha]
  exact exactTransfer_sparse o

theorem Expansion.sparse_front_criterion (e : Expansion ν ρ N) (h : Chain ν σ N A c b)
    (hn : NormalizedModes σ) (o : Offsets) :
    ThermalLimit σ (profile (2*o.α)) ↔
      ∀ τ, TransferCluster ρ τ → SparseOffsets τ o ∧ AngularFront τ := by
  have hx := offset_range o
  rw [e.transfer_clusters h hn hx.1 hx.2]
  have he (τ) (ht : TransferCluster ρ τ) :
      τ = exactTransfer (2*o.α) ↔ SparseOffsets τ o ∧ AngularFront τ := by
    obtain ⟨μ,hc⟩ := ht.joint h
    have hh := (hc.compatible h e hn).1
    rw [← hh.exact_iff hx.1 hx.2,hh.sparse_iff o h.local_power]
  exact ⟨fun ht τ hc => (he τ hc).mp (ht τ hc),fun ht τ hc => (he τ hc).mpr (ht τ hc)⟩

theorem Expansion.sparse_readings_criterion (e : Expansion ν ρ N) (h : Chain ν σ N A c b)
    (hn : NormalizedModes σ) (o : Offsets) :
    ThermalLimit σ (profile (2*o.α)) ↔
      (∀ τ, TransferCluster ρ τ → SparseOffsets τ o) ∧ MomentumReadings ν := by
  have hx := offset_range o
  have hf := e.sparse_front_criterion h hn o
  refine ⟨fun ht => ⟨fun τ hc => (hf.mp ht τ hc).1,h.readings hx.1 hx.2 ht⟩,
    fun ⟨ho,hp⟩ => hf.mpr (fun τ ht => ⟨ho τ ht,?_⟩)⟩
  obtain ⟨μ,hc⟩ := ht.joint h
  exact (hc.compatible h e hn).1.angular_front (hp.moments h hc.components.2) h.local_power

theorem Expansion.offsets_criterion (e : Expansion ν ρ N) (h : Chain ν σ N A c b)
    (hn : NormalizedModes σ) (hb : b < min (2*o.p) o.B) :
    ThermalLimit σ (profile (2*o.α)) ↔
      (∀ τ, TransferCluster ρ τ → TwoOffsets τ o) ∧ MomentumReadings ν := by
  refine ⟨fun ht => ?_,fun ⟨ho,hp⟩ => e.offsets h hn hb ho hp⟩
  obtain ⟨ho,hp⟩ := (e.sparse_readings_criterion h hn o).mp ht
  exact ⟨fun _ hc => (ho _ hc).1,hp⟩

end Quench.Thermal
end
