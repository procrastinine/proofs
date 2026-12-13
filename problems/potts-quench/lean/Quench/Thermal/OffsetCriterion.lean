module

public import Quench.Thermal.AngularLevels

/-!
# Two possible offsets in the thermal lattice criterion

One may give the level count a better exponent than the lattice
envelope. When the envelope itself has sufficiently small exponent,
there is no separate counting condition.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped Real

namespace Quench.Thermal

open Quench.Tower

def SparseOffsets (τ : Measure Transfer) (o : Offsets) : Prop :=
  TwoOffsets τ o ∧ ∃ u, u < min (2*o.p) o.B ∧ TransferCount τ u

variable {ν : ℕ → Measure Lab} {σ : ℕ → ℝ → FiniteMeasure ℝ}
    {N : ℕ → ℝ} {A c b : ℝ} {ρ : ℕ → Measure Transfer}
    {τ : Measure Transfer} {μ : Measure Lab} {o : Offsets} {C : ℝ → ℝ → ℝ}

theorem offset_range (o : Offsets) : 2*o.α ∈ Ioo 0 1 :=
  ⟨mul_pos zero_lt_two o.positive,by linarith [o.gap,o.upper]⟩

theorem offset_count_bound (h : b < min (2*o.p) o.B) : b < 1 + 2*o.α := by
  linarith [(lt_min_iff.mp h).2,o.B_mem.2,o.positive]

theorem SparseOffsets.product (ho : SparseOffsets τ o) (h : TransferGrowth τ b)
    (hb : b < 2) (he : Represents (spatial τ) C) (hf : AngularFront τ) :
    ProductLaw o (levelMass τ o.α) (levelMass τ o.β) := by
  obtain ⟨ht,u,hu,hd⟩ := ho
  exact locality_rigidity (h.positive he _) (h.positive he _) hu (hd.combined o)
    (hf.locality ht h hb)

theorem CylinderSpectrum.offset_law (h : CylinderSpectrum τ μ C b)
    (ho : SparseOffsets τ o) (hp : ExponentialMoments μ Prod.fst) (hb : b < 2) :
    ProductLaw o (levelMass τ o.α) (levelMass τ o.β) :=
  ho.product h.growth hb h.transfer (h.angular_front hp hb)

theorem CylinderSpectrum.offset_phase (h : CylinderSpectrum τ μ C b)
    (ho : SparseOffsets τ o) (hp : ExponentialMoments μ Prod.fst) (hb : b < 2) :
    Phase τ (2*o.α) :=
  ho.1.phase h.growth (h.offset_law ho hp hb).1

theorem Expansion.sparse_offsets (e : Expansion ν ρ N) (h : Chain ν σ N A c b)
    (hn : NormalizedModes σ) (hb : b < 1+2*o.α)
    (ho : ∀ τ, TransferCluster ρ τ → SparseOffsets τ o)
    (hp : ∀ μ, MidpointCluster ν μ → ExponentialMoments μ Prod.fst) :
    ThermalLimit σ (profile (2*o.α)) := by
  have hx := offset_range o
  refine (e.criterion h hn hx.1 hx.2 hb).mpr ⟨fun τ ht => ?_,hp⟩
  obtain ⟨μ,hc⟩ := ht.joint h
  exact (hc.compatible h e hn).1.offset_phase (ho _ ht) (hp _ hc.components.2)
    (by linarith [hx.2])

theorem Expansion.offsets (e : Expansion ν ρ N) (h : Chain ν σ N A c b)
    (hn : NormalizedModes σ) (hb : b < min (2*o.p) o.B)
    (ho : ∀ τ, TransferCluster ρ τ → TwoOffsets τ o)
    (hp : MomentumReadings ν) : ThermalLimit σ (profile (2*o.α)) := by
  refine e.sparse_offsets h hn (offset_count_bound hb) (fun τ ht => ?_) (fun _ hc => hp.moments h hc)
  obtain ⟨μ,hc⟩ := ht.joint h
  exact ⟨ho τ ht,b,hb,(hc.compatible h e hn).1.growth.count⟩

theorem Expansion.magnetic_offsets (e : Expansion ν ρ N) (h : Chain ν σ N A c b)
    (hn : NormalizedModes σ) (hb : b < 2/3)
    (ho : ∀ τ, TransferCluster ρ τ → ∀ᵐ p ∂τ, |(p.2:ℝ)| - 2/3 < p.1 ∧
      (ClassAt (2/15) p ∨ ClassAt (4/3) p))
    (hp : MomentumReadings ν) : ThermalLimit σ (profile (2/15)) := by
  have h₁ : b < min (2*magnetic.p) magnetic.B := by
    norm_num [magnetic,Offsets.p,Offsets.B]
    exact hb
  have h₂ (τ) (ht : TransferCluster ρ τ) : TwoOffsets τ magnetic := by
    norm_num [TwoOffsets,magnetic]
    exact ⟨(ho τ ht).mono fun _ h => h.1,(ho τ ht).mono fun _ h => h.2⟩
  simpa only [magnetic,mul_one_div] using e.offsets h hn h₁ h₂ hp

end Quench.Thermal
end
