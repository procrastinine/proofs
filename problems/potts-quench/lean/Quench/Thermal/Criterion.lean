module

public import Quench.Thermal.MomentumConverse

/-!
# A spectral criterion for thermal quenches

The two spectral representations of an equilibrium limit have different
roles. A congruence for the spatial transfer fixes its phase. Exponential
moments of the midpoint momentum supply a strip of analyticity. Together
they determine the full response. Conversely the response fixes both
spectral conditions, even when several limits are possible a priori.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology

namespace Quench.Thermal

structure CylinderSpectrum (ρ : Measure Transfer) (ν : Measure Lab)
    (C : ℝ → ℝ → ℝ) (b : ℝ) : Prop where
  regular : RegularCylinder C
  mass : sample C 0 0 = 1
  growth : TransferGrowth ρ b
  transfer : Represents (spatial ρ) C
  midpoint : MidpointPair ν C
  energy : ExponentialMoments ν Prod.snd

def SpectralTests (ρ : Measure Transfer) (ν : Measure Lab) (x : ℝ) : Prop :=
  Phase ρ x ∧ ExponentialMoments ν Prod.fst

variable {ρ : Measure Transfer} {ν : Measure Lab} {C : ℝ → ℝ → ℝ} {x b : ℝ}
  {σ : ℕ → ℝ → FiniteMeasure ℝ}

theorem CylinderSpectrum.fixed_iff (h : CylinderSpectrum ρ ν C b)
    (hx : 0 < x) (hx' : x < 1) (hb : b < 1+x) :
    Agree C (normalized x) ↔ SpectralTests ρ ν x := by
  refine ⟨fun he => ⟨h.growth.phase_of_agree h.transfer he,
    h.midpoint.momentum hx h.energy he⟩,fun ⟨hp,hm⟩ => ?_⟩
  have ht : MidpointTails ν := ⟨hm,h.energy⟩
  exact (h.growth.data hp hx').fixed
    (h.midpoint.spatial_strip ht h.transfer h.regular.spatial)
    h.transfer hx hx' hb h.regular (h.midpoint.angular_strip ht) h.mass

theorem CylinderSpectrum.thermal_iff (h : CylinderSpectrum ρ ν C b) (hl : CylinderLimit σ C)
    (hx : 0 < x) (hx' : x < 1) (hb : b < 1+x) :
    ThermalLimit σ (profile x) ↔ SpectralTests ρ ν x :=
  (hl.thermal_iff h.regular hx hx').trans (h.fixed_iff hx hx' hb)

theorem CylinderSpectrum.scalar_iff (h : CylinderSpectrum ρ ν C b) (hl : CylinderLimit σ C)
    (hx : 0 < x) (hx' : x < 1) (hb : b < 1+x) :
    ThermalLimit σ (profile x) ↔
      (∫ p, phaseError x p ∂ρ) = 0 ∧ ExponentialMoments ν Prod.fst := by
  rw [h.thermal_iff hl hx hx' hb,SpectralTests,phase_iff h.growth]

/-- A set of pairs of spectral limits. Each pair represents a limit of
the measured equilibrium data. Conversely, on every sequence of scales
one can extract a further sequence represented by such a pair. -/
structure SpectralLimits (σ : ℕ → ℝ → FiniteMeasure ℝ) (b : ℝ)
    (J : Measure Transfer → Measure Lab → Prop) : Prop where
  compatible : ∀ ρ ν, J ρ ν → ∃ C, CylinderSpectrum ρ ν C b ∧ CylinderCluster σ C
  compact : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∃ ρ ν C, J ρ ν ∧
    CylinderSpectrum ρ ν C b ∧ CylinderCluster (σ ∘ φ) C

theorem SpectralLimits.criterion {J : Measure Transfer → Measure Lab → Prop}
    (h : SpectralLimits σ b J) (hx : 0 < x) (hx' : x < 1) (hb : b < 1+x) :
    ThermalLimit σ (profile x) ↔ ∀ ρ ν, J ρ ν → SpectralTests ρ ν x := by
  refine ⟨fun ht ρ ν hj => ?_,fun ht K hK => ?_⟩
  · obtain ⟨C,hc,hl⟩ := h.compatible ρ ν hj
    exact (hc.fixed_iff hx hx' hb).mp (ht.agree hx hx' hl)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra hn
  obtain ⟨φ,hφ,hf⟩ := exists_seq_forall_of_frequently (not_eventually.mp hn)
  obtain ⟨ρ,ν,C,hj,hc,_,ψ,_,hl⟩ := h.compact φ hφ
  have hu := (hc.thermal_iff hl hx hx' hb).mpr (ht _ _ hj)
  obtain ⟨i,hi⟩ := (Metric.tendstoUniformlyOn_iff.mp (hu K hK) ε hε).exists
  exact hf (ψ i) hi

end Quench.Thermal
end
