import Kpz.ModeExclusion.ExchangeReadings
import Kpz.ModeExclusion.BulkOutcomes

/-!
# A pair of blocks whose measured difference cannot have the proposed law

For each block and time the inner infinite-volume limit is unique.
It is a finite-support probability law. The theorem below rules out
a candidate for its weak limit under exchange scaling.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Fibre Kpz.Setting
open Kpz.LaxFamily Kpz.ModeExclusion.Counting

namespace Kpz.ModeExclusion.Microscopic

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
    {b : ℕ → ℤ} {L : ℕ → ℕ}
    {Ω Ψ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ψ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Ψ} [IsProbabilityMeasure ν]
    {B : Process Ψ} {Y : ι → Process Ω} {α : ι → ℝ}

theorem spinReadings_tendsto (hh : qᴴ = q)
    (hframe : ∀ M : ℕ, ∀ᶠ z in atTop, b z ≤ -(M:ℤ) ∧ (M:ℤ)+1 ≤ b z+L z)
    (N t i j : ℕ) :
    Tendsto (fun z => spinReadings hh N t i j (b z) (L z)) atTop
      (𝓝 (readings (bulkOutcomes hh N t i j))) := by
  have hc : Continuous difference := continuous_snd.sub continuous_fst
  exact (ProbabilityMeasure.continuous_map hc).continuousAt.tendsto.comp
    (spinOutcomes_tendsto hh hframe N t i j)

lemma bulk_to_readings (hh : qᴴ = q)
    (hframe : ∀ M : ℕ, ∀ᶠ z in atTop, b z ≤ -(M:ℤ) ∧ (M:ℤ)+1 ≤ b z+L z)
    {t i j : ℕ} {Q : ProbabilityMeasure ℝ}
    (hw : Tendsto (fun N => readings (bulkOutcomes hh N t i j)) atTop (𝓝 Q)) :
    Tendsto (fun p => spinReadings hh p.1 t i j (b p.2) (L p.2))
      ((atTop : Filter ℕ).curry atTop) (𝓝 Q) := by
  rw [tendsto_def]
  intro s hs
  obtain ⟨u,hu,ho,hQ⟩ := mem_nhds_iff.mp hs
  apply eventually_curry_iff.mpr
  filter_upwards [hw.eventually (ho.mem_nhds hQ)] with N hN
  exact (spinReadings_tendsto hh hframe N t i j).eventually
    (mem_of_superset (ho.mem_nhds hN) hu)

theorem bulk_exclusion [Countable ι] (hd : 2 ≤ d)
    (hh : qᴴ = q) (ht : trace q = 0) (hn : chi q = 1)
    (hs : Summable fun i => α i^2) (hy : ∀ i, GrowthMode μ (Y i))
    (hi : IndependentSum μ Y α ν B) :
    ∃ t : ℕ, 0 < t ∧ ∃ i j : ℕ, ¬Tendsto
      (fun N => readings (bulkOutcomes hh N t i j)) atTop
        (𝓝 (target ν (B t ((i:ℝ)-j)))) := by
  let b (z : ℕ) := -(z:ℤ)
  let L (z : ℕ) := 2*z+1
  have hf (M : ℕ) : ∀ᶠ z in atTop, b z ≤ -(M:ℤ) ∧ (M:ℤ)+1 ≤ b z+L z := by
    filter_upwards [eventually_ge_atTop M] with z hz
    unfold b L
    omega
  by_contra! h
  apply readings_exclusion hd hh ht hn hf hs hy hi
  exact fun t ht' i j => bulk_to_readings hh hf (h t ht' i j)

end Kpz.ModeExclusion.Microscopic
