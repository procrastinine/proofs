module

public import Quench.Thermal.Identification

/-!
# A thermal lattice criterion without a spatial transfer assumption

The normalized pair of null frequencies E+p and E−p must converge,
on compact spectral windows, to independent copies of a fixed law.
That condition is also sufficient, and no mass tightness in momentum
is required. The critical exponent need not be supplied by a separate
estimate on the spatial transfer.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped Real

namespace Quench.Thermal

def MidpointCluster (ν : ℕ → Measure Lab) (μ : Measure Lab) :=
  IsFiniteMeasureOnCompacts μ ∧
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ CompactLimit (ν ∘ φ) atTop μ

variable {ν : ℕ → Measure Lab} {σ : ℕ → ℝ → FiniteMeasure ℝ}
  {N : ℕ → ℝ} {A c b x : ℝ} {μ : Measure Lab}

theorem Chain.cluster_moments (h : Chain ν σ N A c b) (hc : MidpointCluster ν μ) :
    ExponentialMoments μ Prod.snd := by
  obtain ⟨_,φ,hφ,hl⟩ := hc
  exact (h.subsequence hφ).limit_moments hl

theorem Chain.cluster_product (h : Chain ν σ N A c b) (hx : 0 < x) (hx' : x < 1)
    (ht : ThermalLimit σ (profile x)) (hc : MidpointCluster ν μ) : NullProduct μ x := by
  obtain ⟨_,φ,hφ,hl⟩ := hc
  exact ((h.subsequence hφ).product_iff hl hx hx').mp (ht.subsequence hφ)

theorem Chain.midpoint_limit (h : Chain ν σ N A c b) (hx : 0 < x) (hx' : x < 1)
    (ht : ThermalLimit σ (profile x)) (hc : MidpointCluster ν μ) :
    CompactLimit ν atTop μ := by
  have hp := h.cluster_product hx hx' ht hc
  have _ := (h.cluster_moments hc).finite
  intro f hf hk
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra hn
  obtain ⟨φ,hφ,he⟩ := exists_seq_forall_of_frequently (not_eventually.mp hn)
  obtain ⟨η,hi,ψ,hψ,hl⟩ := (h.subsequence hφ).extract
  have hd : MidpointCluster ν η :=
    ⟨hi,φ ∘ ψ,hφ.comp hψ.tendsto_atTop,hl⟩
  have _ := (h.cluster_moments hd).finite
  have hm := (h.cluster_product hx hx' ht hd).unique hp hx hx'
  subst η
  obtain ⟨i,hh⟩ := (Metric.tendsto_nhds.mp (hl f hf hk) ε hε).exists
  exact he (ψ i) hh

theorem Chain.midpoint_criterion (h : Chain ν σ N A c b) (hx : 0 < x) (hx' : x < 1) :
    ThermalLimit σ (profile x) ↔
      ∃ μ : Measure Lab, IsFiniteMeasure μ ∧ NullProduct μ x ∧ CompactLimit ν atTop μ := by
  refine ⟨fun ht => ?_,fun ⟨_,_,hp,hl⟩ => (h.product_iff hl hx hx').mpr hp⟩
  obtain ⟨μ,hi,φ,hφ,hl⟩ := h.extract
  have hc : MidpointCluster ν μ := ⟨hi,φ,hφ.tendsto_atTop,hl⟩
  exact ⟨μ,(h.cluster_moments hc).finite,h.cluster_product hx hx' ht hc,
    h.midpoint_limit hx hx' ht hc⟩

theorem Chain.midpoint_clusters_criterion (h : Chain ν σ N A c b) (hx : 0 < x) (hx' : x < 1) :
    ThermalLimit σ (profile x) ↔ ∀ μ, MidpointCluster ν μ → NullProduct μ x := by
  refine ⟨fun ht _ => h.cluster_product hx hx' ht,fun hp K hK => ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra hn
  obtain ⟨φ,hφ,hf⟩ := exists_seq_forall_of_frequently (not_eventually.mp hn)
  obtain ⟨η,hi,ψ,hψ,hl⟩ := (h.subsequence hφ).extract
  have hc : MidpointCluster ν η := ⟨hi,φ ∘ ψ,hφ.comp hψ.tendsto_atTop,hl⟩
  have ht := (((h.subsequence hφ).subsequence hψ.tendsto_atTop).product_iff hl hx hx').mpr (hp _ hc)
  obtain ⟨i,hh⟩ := (Metric.tendstoUniformlyOn_iff.mp (ht K hK) ε hε).exists
  exact hf (ψ i) hh

theorem Chain.joint_domain (h : Chain ν σ N A c b) (hx : 0 < x) (hx' : x < 1)
    (ht : ThermalLimit σ (profile x)) (hc : MidpointCluster ν μ) (a s : ℝ) :
    (Integrable (jointWeight a s) μ ↔ |a| + |s| < π) ∧
    (|a| + |s| < π →
      (∫ q, jointWeight a s q ∂μ) = jointDenominator a s ^ (-x) / intensity x) := by
  have he := h.cluster_moments hc
  obtain ⟨_,φ,hφ,hl⟩ := hc
  have hm := ((h.subsequence hφ).midpoint_iff hl hx hx').mp (ht.subsequence hφ)
  have ha : Agree (normalized x) (normalized x) := fun _ _ _ _ => rfl
  have hv : MidpointTails μ := ⟨hm.momentum hx he ha,he⟩
  exact ⟨hm.joint_iff hv ha hx hx',hm.joint hv ha⟩

end Quench.Thermal
end
