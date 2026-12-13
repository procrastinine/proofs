module

public import Kpz.Profile.WaveSquareAscoli
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Joint weak limits of analytic curve arrays

A single family of local tail estimates suffices for the existence of
a weakly convergent subsequence, by tightness in the compact-open topology.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace Kpz.Profile.UniformColour.Certificate.Square.Disk

theorem exceptional_measurable (n : ℕ) (B : ℝ) :
    MeasurableSet {f : Curve | ¬Bound n B f} := by
  exact ((bound_closed n B).preimage
    (show Continuous (fun f : Curve => (f : ℂ → ℂ)) from
      continuous_pi (fun z => continuous_eval_const z))).measurableSet.compl

theorem cluster {ι : Type} [Countable ι] (μ : ℕ → ProbabilityMeasure (ι → Curve))
    (h : ∀ i : ι, ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 0 < B → ∀ j,
      (μ j : Measure (ι → Curve)) {f | ¬Bound n (64*B) (f i)} ≤ ENNReal.ofReal (C/B)) :
    ∃ ν : ProbabilityMeasure (ι → Curve), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (μ ∘ φ) atTop (𝓝 ν) := by
  have ht : IsTightMeasureSet {((ν : ProbabilityMeasure (ι → Curve)) : Measure (ι → Curve)) |
      ν ∈ range μ} := by
    apply tight
    intro i n ε hε
    obtain ⟨C,hC,hb⟩ := h i n
    obtain ⟨δ,_,hδ,hδε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
    have hd := ENNReal.ofReal_pos.mp hδ
    refine ⟨64 * (C/δ),fun j => (hb (C/δ) (by positivity) j).trans ?_⟩
    rw [div_div_cancel₀ hC.ne']
    exact hδε.le
  have hc := isCompact_closure_of_isTightMeasureSet (S := range μ) ht
  obtain ⟨ν,_,φ,hφ,hd⟩ := hc.tendsto_subseq (x := μ)
    (fun j => subset_closure (mem_range_self j))
  exact ⟨ν,φ,hφ,hd⟩

end Kpz.Profile.UniformColour.Certificate.Square.Disk
