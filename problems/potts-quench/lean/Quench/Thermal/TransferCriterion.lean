module

public import Quench.Thermal.ExactTransfer

/-!
# A full transfer criterion for thermal response

The entire positive spatial spectrum converges on compact tests
exactly when the quench converges to the thermal profile. This
version only requires the envelope stated in the chain hypotheses,
since it compares the full measure to a known expansion.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped Real

namespace Quench.Thermal

open Complex

variable {ν : ℕ → Measure Lab} {σ : ℕ → ℝ → FiniteMeasure ℝ}
    {N : ℕ → ℝ} {A c b x : ℝ} {ρ : ℕ → Measure Transfer}
    {τ : Measure Transfer} {μ : Measure Lab} {C : ℝ → ℝ → ℝ}

theorem RegularCylinder.of_scaled (h : RegularCylinder C) (hx : 0 < x) (hx' : x < 1)
    (hm : sample C 0 0 = 1)
    (he : ∀ r, 0 < r → ∀ θ ∈ Ioo 0 (2*π), C r θ = A * normalized x r θ) :
    Agree C (normalized x) := by
  let D (r θ : ℝ) := A * normalized x r θ
  have hr := normalized_regular hx hx'
  have hd (r : ℝ) (hr' : 0 < r) : EqOn (C r) (D r) (Ioc 0 (2*π)) := by
    have ha : EqOn (C r) (D r) (Ioo 0 (2*π)) := fun θ hθ => he r hr' θ hθ
    have hu := ha.closure (h.section_continuous hr'.ne')
      (continuous_const.mul (hr.section_continuous hr'.ne'))
    rw [closure_Ioo (by positivity : (0:ℝ) ≠ 2*π)] at hu
    exact hu.mono Ioc_subset_Icc_self
  have hg : Agree C D := by
    intro r hr'
    rcases lt_or_gt_of_ne hr' with hs|hs
    · have ht := hd _ (neg_pos.mpr hs)
      have hv : D (-r) = D r := by
        funext θ
        unfold D
        rw [hr.spatial]
      rwa [h.spatial,hv] at ht
    exact hd _ hs
  have hh : sample D 0 0 = A * sample (normalized x) 0 0 := by
    simp [sample,coefficient,D,integral_const_mul]
  rw [hg.sample_eq,hh,normalized_sample hx hx',
    (profile_initial hx hx' 0).symm,profile_origin hx hx',mul_one] at hm
  intro r hr' θ hθ
  rw [hg r hr' hθ]
  simp [D,hm]

theorem CylinderSpectrum.exact_iff (h : CylinderSpectrum τ μ C b) (hx : 0 < x) (hx' : x < 1) :
    Agree C (normalized x) ↔ τ = exactTransfer x := by
  refine ⟨h.growth.exact h.transfer hx hx',fun he => ?_⟩
  refine h.regular.of_scaled (A := 1) hx hx' h.mass (fun r hr θ hθ => ?_)
  rw [one_mul]
  apply ofReal_injective
  rw [← h.transfer θ hθ r hr,he,exactTransfer_spatial hx hx' hr]

theorem SpectralLimits.exact_criterion {J : Measure Transfer → Measure Lab → Prop}
    (h : SpectralLimits σ b J) (hx : 0 < x) (hx' : x < 1) :
    ThermalLimit σ (profile x) ↔ ∀ τ μ, J τ μ → τ = exactTransfer x := by
  refine ⟨fun ht τ μ hj => ?_,fun ht K hK => ?_⟩
  · obtain ⟨C,hc,hl⟩ := h.compatible τ μ hj
    exact (hc.exact_iff hx hx').mp (ht.agree hx hx' hl)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra hn
  obtain ⟨φ,hφ,hf⟩ := exists_seq_forall_of_frequently (not_eventually.mp hn)
  obtain ⟨τ,μ,C,hj,hc,_,ψ,_,hl⟩ := h.compact φ hφ
  have hu := (hl.thermal_iff hc.regular hx hx').mpr ((hc.exact_iff hx hx').mpr (ht _ _ hj))
  obtain ⟨i,hi⟩ := (Metric.tendstoUniformlyOn_iff.mp (hu K hK) ε hε).exists
  exact hf (ψ i) hi

theorem Expansion.transfer_clusters (e : Expansion ν ρ N) (h : Chain ν σ N A c b)
    (hn : NormalizedModes σ) (hx : 0 < x) (hx' : x < 1) :
    ThermalLimit σ (profile x) ↔ ∀ τ, TransferCluster ρ τ → τ = exactTransfer x := by
  rw [(e.limits h hn).exact_criterion hx hx']
  refine ⟨fun ht τ hc => ?_,fun ht τ _ hj => ht τ hj.components.1⟩
  obtain ⟨μ,hj⟩ := hc.joint h
  exact ht _ _ hj

theorem Expansion.transfer_criterion (e : Expansion ν ρ N) (h : Chain ν σ N A c b)
    (hn : NormalizedModes σ) (hx : 0 < x) (hx' : x < 1) :
    ThermalLimit σ (profile x) ↔ CompactLimit ρ atTop (exactTransfer x) := by
  rw [e.transfer_clusters h hn hx hx']
  refine ⟨fun ht f hf hk => ?_,fun hl τ ⟨_,φ,hφ,hc⟩ => ?_⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    by_contra hh
    obtain ⟨φ,hφ,he⟩ := exists_seq_forall_of_frequently (not_eventually.mp hh)
    obtain ⟨η,hi,ψ,hψ,hl⟩ := (e.subsequence φ).extract (h.subsequence hφ)
    have hu : TransferCluster ρ η := ⟨hi,φ ∘ ψ,hφ.comp hψ.tendsto_atTop,hl⟩
    rw [ht η hu] at hl
    obtain ⟨i,hh'⟩ := (Metric.tendsto_nhds.mp (hl f hf hk) ε hε).exists
    exact he (ψ i) hh'
  have := (transferHeat_positive 1).finiteOnCompacts
    ((exactTransfer_growth hx hx').integrable _ one_pos)
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  exact tendsto_nhds_unique (hc f f.continuous f.hasCompactSupport)
    ((hl f f.continuous f.hasCompactSupport).comp hφ)

end Quench.Thermal
end
