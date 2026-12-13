module

public import Quench.Thermal.LatticeSpectrum

/-!
# The phase and momentum criterion for a thermal lattice quench

Every convergent subsequence of either equilibrium spectrum has a
further subsequence on which both converge. The corresponding cylinder
is regular and has unit mass. The two conditions can therefore be
tested on the two collections of limits separately.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology

namespace Quench.Thermal

def TransferCluster (ρ : ℕ → Measure Transfer) (τ : Measure Transfer) :=
  IsFiniteMeasureOnCompacts τ ∧
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ CompactLimit (ρ ∘ φ) atTop τ

def JointCluster (ν : ℕ → Measure Lab) (ρ : ℕ → Measure Transfer)
    (τ : Measure Transfer) (μ : Measure Lab) :=
  IsFiniteMeasureOnCompacts τ ∧ IsFiniteMeasureOnCompacts μ ∧
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ CompactLimit (ρ ∘ φ) atTop τ ∧
      CompactLimit (ν ∘ φ) atTop μ

variable {ν : ℕ → Measure Lab} {σ : ℕ → ℝ → FiniteMeasure ℝ}
    {N : ℕ → ℝ} {A c b x : ℝ} {ρ : ℕ → Measure Transfer}
    {τ : Measure Transfer} {μ : Measure Lab}

theorem NormalizedModes.subsequence (hn : NormalizedModes σ) (φ : ℕ → ℕ) :
    NormalizedModes (σ ∘ φ) := fun i => hn (φ i)

theorem JointCluster.components (h : JointCluster ν ρ τ μ) :
    TransferCluster ρ τ ∧ MidpointCluster ν μ := by
  obtain ⟨ht,hm,φ,hφ,hl,hi⟩ := h
  exact ⟨⟨ht,φ,hφ,hl⟩,⟨hm,φ,hφ,hi⟩⟩

theorem JointCluster.subsequence (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (h : JointCluster (ν ∘ φ) (ρ ∘ φ) τ μ) : JointCluster ν ρ τ μ := by
  obtain ⟨ht,hm,ψ,hψ,hl,hi⟩ := h
  exact ⟨ht,hm,φ ∘ ψ,hφ.comp hψ,hl,hi⟩

theorem TransferCluster.joint (hc : TransferCluster ρ τ) (h : Chain ν σ N A c b) :
    ∃ μ, JointCluster ν ρ τ μ := by
  obtain ⟨ht,φ,hφ,hl⟩ := hc
  obtain ⟨μ,hm,ψ,hψ,hi⟩ := (h.subsequence hφ).extract
  exact ⟨μ,ht,hm,φ ∘ ψ,hφ.comp hψ.tendsto_atTop,hl.subsequence hψ.tendsto_atTop,hi⟩

theorem MidpointCluster.joint (hc : MidpointCluster ν μ) (h : Chain ν σ N A c b)
    (e : Expansion ν ρ N) : ∃ τ, JointCluster ν ρ τ μ := by
  obtain ⟨hm,φ,hφ,hi⟩ := hc
  obtain ⟨τ,ht,ψ,hψ,hl⟩ := (e.subsequence φ).extract (h.subsequence hφ)
  exact ⟨τ,ht,hm,φ ∘ ψ,hφ.comp hψ.tendsto_atTop,hl,hi.subsequence hψ.tendsto_atTop⟩

theorem JointCluster.compatible (hc : JointCluster ν ρ τ μ) (h : Chain ν σ N A c b)
    (e : Expansion ν ρ N) (hn : NormalizedModes σ) :
    CylinderSpectrum τ μ (closedTransfer τ) b ∧ CylinderCluster σ (closedTransfer τ) := by
  obtain ⟨_,_,φ,hφ,hl,hi⟩ := hc
  have hs := (e.subsequence φ).spectrum (h.subsequence hφ) (hn.subsequence φ) hl hi
  exact ⟨hs,hs.regular,φ,hφ,(e.subsequence φ).closed_limit (h.subsequence hφ) hl hi⟩

theorem Expansion.limits (e : Expansion ν ρ N) (h : Chain ν σ N A c b)
    (hn : NormalizedModes σ) : SpectralLimits σ b (JointCluster ν ρ) := by
  refine ⟨fun _ _ hc => ⟨_,hc.compatible h e hn⟩,fun φ hφ => ?_⟩
  have hs := h.subsequence hφ
  obtain ⟨τ,ht,ψ,hψ,hl⟩ := (e.subsequence φ).extract hs
  have hc : TransferCluster (ρ ∘ φ) τ := ⟨ht,ψ,hψ.tendsto_atTop,hl⟩
  obtain ⟨μ,hm⟩ := hc.joint hs
  exact ⟨τ,μ,_,hm.subsequence φ hφ,hm.compatible hs (e.subsequence φ) (hn.subsequence φ)⟩

theorem Expansion.criterion (e : Expansion ν ρ N) (h : Chain ν σ N A c b)
    (hn : NormalizedModes σ) (hx : 0 < x) (hx' : x < 1) (hb : b < 1+x) :
    ThermalLimit σ (profile x) ↔
      (∀ τ, TransferCluster ρ τ → Phase τ x) ∧
      (∀ μ, MidpointCluster ν μ → ExponentialMoments μ Prod.fst) := by
  rw [(e.limits h hn).criterion hx hx' hb]
  refine ⟨fun he => ⟨fun τ ht => ?_,fun μ hm => ?_⟩,fun ⟨ht,hm⟩ τ μ hc =>
    ⟨ht τ hc.components.1,hm μ hc.components.2⟩⟩
  · obtain ⟨μ,hc⟩ := ht.joint h
    exact (he _ _ hc).1
  · obtain ⟨τ,hc⟩ := hm.joint h e
    exact (he _ _ hc).2

end Quench.Thermal
end
