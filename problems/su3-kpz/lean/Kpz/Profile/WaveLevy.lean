module

public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Recognizing the limit of a family of real probability laws

Pointwise convergence of characteristic functions to a function
continuous at zero first gives tightness along a sequence. A weak
subsequence limit then identifies the target probability, and the
Lévy convergence theorem gives convergence for the full family.
-/

@[expose] public section
noncomputable section

open Real Filter Set MeasureTheory
open scoped Topology ENNReal

namespace Kpz.Profile.Frequency

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {P : ι → ProbabilityMeasure ℝ}
  {f : ℝ → ℂ} {μ : ProbabilityMeasure ℝ}

theorem law_of_characteristic [l.NeBot] (hf : ContinuousAt f 0)
    (h : ∀ t, Tendsto (fun k => charFun (P k) t) l (𝓝 (f t))) :
    ∃ μ : ProbabilityMeasure ℝ, ∀ t, charFun (μ : Measure ℝ) t = f t := by
  obtain ⟨u,hu⟩ := exists_seq_tendsto l
  let Q := P ∘ u
  have he (t : ℝ) : Tendsto (fun n => charFun (Q n) t) atTop (𝓝 (f t)) := (h t).comp hu
  have ht := isTightMeasureSet_of_tendsto_charFun hf he
  have hc : IsCompact (closure (range Q)) := isCompact_closure_of_isTightMeasureSet
    (by simpa [Set.range] using ht)
  obtain ⟨ν,_,φ,hφ,hν⟩ := hc.tendsto_subseq (x := Q) (fun n => subset_closure (mem_range_self n))
  exact ⟨ν,fun t => tendsto_nhds_unique
    (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hν t) ((he t).comp hφ.tendsto_atTop)⟩

theorem tendsto_of_characteristic
    (h : ∀ t, Tendsto (fun k => charFun (P k) t) l (𝓝 (charFun (μ : Measure ℝ) t))) :
    Tendsto P l (𝓝 μ) := by
  refine tendsto_iff_seq_tendsto.mpr fun u hu => ?_
  exact ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => (h t).comp hu

lemma symmetric {F : ℝ → ℝ} (h : ∀ t, charFun (μ : Measure ℝ) t = F t) :
    (μ : Measure ℝ).map (fun y => -y) = μ := by
  rw [show (fun y : ℝ => -y) = ((-1:ℝ) * ·) by funext y; ring]
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_map_mul,neg_one_mul,charFun_neg,h,Complex.conj_ofReal]

end Kpz.Profile.Frequency
