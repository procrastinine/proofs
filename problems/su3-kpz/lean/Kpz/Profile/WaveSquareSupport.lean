module

public import Kpz.Profile.WaveSquareTable

/-!
# Sample limits in a weakly convergent family

An almost sure property of a weak limit can be verified on deterministic
convergent sequences of samples, even when the sample spaces change.
The approximation below uses the closed sets obtained from the tails of
the family. It does not require any coupling theorem.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Metric Filter
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate.Square.Disk

theorem supported {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : ℕ → ProbabilityMeasure X}
    {ν : ProbabilityMeasure X} (hh : Tendsto μ atTop (𝓝 ν))
    {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)] {ρ : ∀ j, Measure (Ω j)}
    {f : ∀ j, Ω j → X} (hρ : ∀ j, MeasurePreserving (f j) (ρ j) (μ j))
    {g : ∀ j, Ω j → Prop} (hg : ∀ j, ∀ᵐ ω ∂ρ j, g j ω) :
    ∀ᵐ x ∂(ν : Measure X), ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      ∃ ω : ∀ j, Ω (φ j), (∀ j, g (φ j) (ω j)) ∧ Tendsto (fun j => f (φ j) (ω j)) atTop (𝓝 x) := by
  let K := fun k : ℕ => closure {x : X | ∃ j, k ≤ j ∧ ∃ p : Ω j, g j p ∧ f j p = x}
  have hm (k : ℕ) : ∀ᵐ x ∂(ν : Measure X), x ∈ K k := by
    have ho : IsOpen (K k)ᶜ := isClosed_closure.isOpen_compl
    have hv : (fun j => (μ j : Measure X) (K k)ᶜ) =ᶠ[atTop] fun _ => 0 := by
      filter_upwards [eventually_ge_atTop k] with j hj
      rw [← (hρ j).measure_preimage ho.measurableSet.nullMeasurableSet]
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [hg j] with p hp he
      exact he (subset_closure (show f j p ∈ {x : X | ∃ j, k ≤ j ∧ ∃ p : Ω j, g j p ∧ f j p = x}
        from ⟨j,hj,p,hp,rfl⟩))
    have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hh ho
    rw [liminf_congr hv,liminf_const] at h
    exact ae_iff.mpr (le_bot_iff.mp h)
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  filter_upwards [ae_all_iff.mpr hm] with x hx
  have h (k : ℕ) : ∃ j, k ≤ j ∧ ∃ p : Ω j, g j p ∧ dist (f j p) x < 1/((k:ℝ)+1) := by
    obtain ⟨y,⟨j,hj,p,hp,rfl⟩,hy⟩ := Metric.mem_closure_iff.mp (hx k)
      (1/((k:ℝ)+1)) (by positivity)
    exact ⟨j,hj,p,hp,by rw [dist_comm]; exact hy⟩
  choose φ hφ ω hp hω using h
  refine ⟨φ,tendsto_atTop_mono hφ tendsto_id,ω,hp,tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  exact squeeze_zero (fun _ => dist_nonneg) (fun j => (hω j).le)
    tendsto_one_div_add_atTop_nhds_zero_nat

end Kpz.Profile.UniformColour.Certificate.Square.Disk
