module

public import Quench.Thermal.Uniqueness

/-!
# Equivalence for arbitrary equilibrium limits

One can take a further subsequence for the equilibrium measurements.
Given this compactness, a single real-time profile is equivalent to a
single normalized equilibrium cylinder outside the zero-separation line.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology

namespace Quench.Thermal

def CylinderLimit (σ : ℕ → ℝ → FiniteMeasure ℝ) (C : ℝ → ℝ → ℝ) : Prop :=
  ∀ (k : ℕ → ℝ) (κ : ℝ), Tendsto k atTop (𝓝 κ) → ∀ m,
    Tendsto (fun i => coefficient (equilibrium (σ i (k i))) m) atTop (𝓝 (sample C κ m))

def ThermalLimit (σ : ℕ → ℝ → FiniteMeasure ℝ) (F : ℝ × ℝ → ℝ) : Prop :=
  LocallyUniform (fun i y => cosine (σ i y.1) y.2) F

def CylinderCluster (σ : ℕ → ℝ → FiniteMeasure ℝ) (C : ℝ → ℝ → ℝ) : Prop :=
  RegularCylinder C ∧ ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ CylinderLimit (σ ∘ φ) C

def CylinderCompact (σ : ℕ → ℝ → FiniteMeasure ℝ) : Prop :=
  ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∃ C, CylinderCluster (σ ∘ φ) C

variable {σ : ℕ → ℝ → FiniteMeasure ℝ} {C D : ℝ → ℝ → ℝ} {x : ℝ} {F : ℝ × ℝ → ℝ}

theorem ThermalLimit.subsequence (h : ThermalLimit σ F)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) : ThermalLimit (σ ∘ φ) F := by
  intro K hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  exact hφ.eventually (Metric.tendstoUniformlyOn_iff.mp (h K hK) ε hε)

theorem CylinderLimit.unique (hc : RegularCylinder C) (hd : RegularCylinder D)
    (hl : CylinderLimit σ C) (hm : CylinderLimit σ D) : Agree C D := by
  apply hc.ext hd
  funext κ m
  exact tendsto_nhds_unique (hl (fun _ => κ) κ tendsto_const_nhds m)
    (hm (fun _ => κ) κ tendsto_const_nhds m)

theorem CylinderLimit.thermal_iff (hc : RegularCylinder C) (hl : CylinderLimit σ C)
    (hx : 0 < x) (hx' : x < 1) :
    ThermalLimit σ (profile x) ↔ Agree C (normalized x) := by
  rw [ThermalLimit,← cylinder_criterion hx hx' σ]
  refine ⟨hl.unique hc (normalized_regular hx hx'),fun he k κ hk m => ?_⟩
  rw [← he.sample_eq]
  exact hl k κ hk m

theorem ThermalLimit.agree (ht : ThermalLimit σ (profile x)) (hx : 0 < x) (hx' : x < 1)
    (h : CylinderCluster σ C) : Agree C (normalized x) := by
  obtain ⟨hc,φ,hφ,hl⟩ := h
  exact (hl.thermal_iff hc hx hx').mp (ht.subsequence hφ)

theorem CylinderCluster.subsequence (h : CylinderCluster (σ ∘ φ) C)
    (hφ : Tendsto φ atTop atTop) : CylinderCluster σ C := by
  obtain ⟨hc,ψ,hψ,hl⟩ := h
  exact ⟨hc,φ ∘ ψ,hφ.comp hψ,hl⟩

theorem cluster_criterion (hk : CylinderCompact σ) (hx : 0 < x) (hx' : x < 1) :
    ThermalLimit σ (profile x) ↔
      ∀ C, CylinderCluster σ C → Agree C (normalized x) := by
  refine ⟨fun h _ hc => h.agree hx hx' hc,fun ha K hK => ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra hn
  obtain ⟨φ,hφ,hf⟩ := exists_seq_forall_of_frequently (not_eventually.mp hn)
  obtain ⟨C,hc⟩ := hk φ hφ
  have he := ha C (hc.subsequence hφ)
  obtain ⟨hr,ψ,_,hl⟩ := hc
  have ht := (hl.thermal_iff hr hx hx').mpr he
  obtain ⟨i,hi⟩ := (Metric.tendstoUniformlyOn_iff.mp (ht K hK) ε hε).exists
  exact hf (ψ i) hi

end Quench.Thermal
end
