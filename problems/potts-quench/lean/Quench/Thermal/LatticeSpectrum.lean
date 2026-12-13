module

public import Quench.Thermal.Agreement

/-!
# The equilibrium cylinder from two lattice spectra

Use the real part of the transfer and its angular reflection to define
the extension across the seam. In the interior the two terms already
agree with the full midpoint pair. The normalization is inherited from
the zero mode of the Kubo spectrum.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Complex
open scoped Real

namespace Quench.Thermal

def closedTransfer (τ : Measure Transfer) (r θ : ℝ) :=
  ((spatial τ θ ↑|r|).re + (spatial τ (2*π-θ) ↑|r|).re) / 2

variable {ν : ℕ → Measure Lab} {σ : ℕ → ℝ → FiniteMeasure ℝ}
    {N : ℕ → ℝ} {A c b θ r : ℝ} {ρ : ℕ → Measure Transfer}
    {τ : Measure Transfer} {μ : Measure Lab}

theorem TransferGrowth.joint (h : TransferGrowth τ b) (hr : r ≠ 0) (θ : ℝ) :
    ContinuousAt (fun p : Lab => spatial τ p.2 ↑|p.1|) (r,θ) := by
  have hp := abs_pos.mpr hr
  refine continuousAt_of_dominated (F := fun p : Lab => transferWave p.2 ↑|p.1|)
    (.of_forall fun _ => (transferWave_measurable _ _).aestronglyMeasurable) ?_
    (h.integrable _ (half_pos hp)) (ae_of_all _ fun _ => by unfold transferWave;fun_prop)
  filter_upwards [(continuous_fst.abs.tendsto (r,θ)).eventually
    (lt_mem_nhds (half_lt_self hp))] with q hq
  exact ae_of_all _ fun p => (transferWave_norm _ _ _).trans_le (transferHeat_anti hq.le p)

theorem TransferGrowth.closed_continuous (h : TransferGrowth τ b) (hr : r ≠ 0) (θ : ℝ) :
    ContinuousAt (Function.uncurry (closedTransfer τ)) (r,θ) := by
  have hc := h.joint hr θ
  have hd := (h.joint hr (2*π-θ)).comp (x := (r,θ))
    (f := fun p : Lab => (p.1,2*π-p.2)) (by fun_prop)
  exact ((continuous_re.continuousAt.comp hc).add (continuous_re.continuousAt.comp hd)).div_const _

variable [IsFiniteMeasureOnCompacts τ] [IsFiniteMeasureOnCompacts μ]

theorem Expansion.closed_eq (e : Expansion ν ρ N) (h : Chain ν σ N A c b)
    (hl : CompactLimit ρ atTop τ) (hm : CompactLimit ν atTop μ)
    (hr : r ≠ 0) (hθ : θ ∈ Ioo 0 (2*π)) : closedTransfer τ r θ = pair μ r θ := by
  have ht : 2*π-θ ∈ Ioo 0 (2*π) := ⟨sub_pos.mpr hθ.2,by linarith [hθ.1]⟩
  have he := h.limit_reflections hm
  have hu : pair μ |r| = pair μ r := by
    rcases le_total r 0 with hh|hh
    · rw [abs_of_nonpos hh,he.spatial]
    · rw [abs_of_nonneg hh]
  rw [closedTransfer,e.agreement h hl hm hθ (abs_pos.mpr hr),
    e.agreement h hl hm ht (abs_pos.mpr hr),he.real,he.real,ofReal_re,ofReal_re,hu,he.temporal]
  ring

theorem Expansion.closed_regular (e : Expansion ν ρ N) (h : Chain ν σ N A c b)
    (hl : CompactLimit ρ atTop τ) (hm : CompactLimit ν atTop μ) :
    RegularCylinder (closedTransfer τ) := by
  refine ⟨(h.limit_pair_integrable hm).congr ?_,
    fun _ hr => (e.limit_growth h hl).closed_continuous hr,fun r => ?_,fun r _ t => ?_⟩
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_off_origin,
      Measure.quasiMeasurePreserving_snd.ae ae_angle] with q hr hθ
    exact (e.closed_eq h hl hm hr hθ).symm
  · ext1 θ
    simp only [closedTransfer,abs_neg]
  · simp only [closedTransfer,sub_sub_cancel,add_comm]

theorem Expansion.closed_midpoint (e : Expansion ν ρ N) (h : Chain ν σ N A c b)
    (hl : CompactLimit ρ atTop τ) (hm : CompactLimit ν atTop μ) :
    MidpointPair μ (closedTransfer τ) := by
  intro r hr θ hθ
  rw [e.closed_eq h hl hm hr hθ,(h.limit_reflections hm).real]

theorem Expansion.closed_limit (e : Expansion ν ρ N) (h : Chain ν σ N A c b)
    (hl : CompactLimit ρ atTop τ) (hm : CompactLimit ν atTop μ) :
    CylinderLimit σ (closedTransfer τ) := by
  intro k κ hk m
  rw [← (e.closed_midpoint h hl hm).samples (h.limit_reflections hm)]
  exact h.cylinder_limit hm k κ hk m

theorem Expansion.spectrum (e : Expansion ν ρ N) (h : Chain ν σ N A c b)
    (hn : NormalizedModes σ) (hl : CompactLimit ρ atTop τ) (hm : CompactLimit ν atTop μ) :
    CylinderSpectrum τ μ (closedTransfer τ) b := by
  refine ⟨e.closed_regular h hl hm,?_,e.limit_growth h hl,?_,
    e.closed_midpoint h hl hm,h.limit_moments hm⟩
  · have ht := e.closed_limit h hl hm (fun _ => 0) 0 tendsto_const_nhds 0
    simp only [equilibrium_coefficient,reading_zero,hn _] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  · intro θ hθ r hr
    exact (e.agreement h hl hm hθ hr).trans (e.closed_midpoint h hl hm r hr.ne' θ hθ)

theorem Expansion.thermal_iff (e : Expansion ν ρ N) (h : Chain ν σ N A c b)
    (hn : NormalizedModes σ) (hl : CompactLimit ρ atTop τ) (hm : CompactLimit ν atTop μ)
    {x : ℝ} (hx : 0 < x) (hx' : x < 1) (hb : b < 1+x) :
    ThermalLimit σ (profile x) ↔ SpectralTests τ μ x :=
  (e.spectrum h hn hl hm).thermal_iff (e.closed_limit h hl hm) hx hx' hb

end Quench.Thermal
end
