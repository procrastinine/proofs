import Kpz.ModeExclusion.BlockMeasurement
import Kpz.ModeExclusion.CountingOrdered
import Kpz.ModeExclusion.ExchangeExclusion

/-!
# A weak-law exclusion for two projective measurements

The thermodynamic limit comes first, at fixed block size and lag.
The second limit dilates length by N² and time by N³. The comparison
uses only convergence in law, without imposing moment convergence.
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

def spinReadings (hh : qᴴ = q) (N t i j : ℕ) (b : ℤ) (L : ℕ) : ProbabilityMeasure ℝ :=
  @readings (spinOutcomes hh N t i j b L) (spinOutcomes_prob hh N t i j b L)

def target (ν : Measure Ψ) [IsProbabilityMeasure ν] (X : Ψ → ℝ) : ProbabilityMeasure ℝ :=
  ProbabilityMeasure.map (⟨ν,inferInstance⟩ : ProbabilityMeasure Ψ) X

def MatchesReadings (hh : qᴴ = q) (b : ℕ → ℤ) (L : ℕ → ℕ)
    (ν : Measure Ψ) [IsProbabilityMeasure ν] (B : Process Ψ) : Prop :=
  ∀ t : ℕ, 0 < t → ∀ i j : ℕ, Tendsto
    (fun p => spinReadings hh p.1 t i j (b p.2) (L p.2))
    ((atTop : Filter ℕ).curry atTop) (𝓝 (target ν (B t ((i:ℝ)-j))))

lemma sixth_le (hh : qᴴ = q) (ht : trace q = 0) (hn : chi q = 1) :
    ∀ᶠ N in atTop, (blockMoment q N 6).re ≤ 16 := by
  have h := (Complex.continuous_re.tendsto _).comp (block_sixth hh ht hn)
  exact (h.eventually (gt_mem_nhds (show (15:ℂ).re < 16 by norm_num))).mono fun _ hx => hx.le

lemma readings_limit (hh : qᴴ = q) (ht : trace q = 0) (hn : chi q = 1)
    (hframe : ∀ M : ℕ, ∀ᶠ z in atTop, b z ≤ -(M:ℤ) ∧ (M:ℤ)+1 ≤ b z+L z)
    {t i j : ℕ} {Q : ProbabilityMeasure ℝ}
    (hw : Tendsto (fun p => spinReadings hh p.1 t i j (b p.2) (L p.2))
      ((atTop : Filter ℕ).curry atTop) (𝓝 Q)) :
    Tendsto (fun N => blockCumulant q N t i j) atTop (𝓝 (cumulant (Q : Measure ℝ) id)) := by
  let M := fun N z => spinOutcomes hh N t i j (b z) (L z)
  let _ : ∀ N z, IsProbabilityMeasure (M N z) := fun N z => spinOutcomes_prob hh N t i j (b z) (L z)
  apply ordered (M:=M) (fun N z => spinOutcomes_integrable hh N t i j (b z) (L z)) _
    (fun N => spinOutcomes_cumulant hh hframe N t i j) hw
  filter_upwards [sixth_le hh ht hn] with N hN
  filter_upwards [spinOutcomes_marginals hh hframe N t i j] with z hz
  exact ⟨(hz 6).1.trans_le hN,(hz 6).2.trans_le hN⟩

theorem readings_exclusion [Countable ι] (hd : 2 ≤ d)
    (hh : qᴴ = q) (ht : trace q = 0) (hn : chi q = 1)
    (hframe : ∀ M : ℕ, ∀ᶠ z in atTop, b z ≤ -(M:ℤ) ∧ (M:ℤ)+1 ≤ b z+L z)
    (hs : Summable fun i => α i^2) (hy : ∀ i, GrowthMode μ (Y i))
    (hi : IndependentSum μ Y α ν B) :
    ¬MatchesReadings hh b L ν B := by
  intro hw
  apply exchange_exclusion hd hh ht hn hs hy hi
  intro t ht' i j
  obtain ⟨_,_,_,_,_,_,_,he⟩ := hi t ((i:ℝ)-j) (by exact_mod_cast ht')
  have hl := readings_limit hh ht hn hframe (hw t ht' i j)
  change Tendsto _ _ (𝓝 (cumulant (ν.map (B t ((i:ℝ)-j))) id)) at hl
  rw [cumulant_map he.aemeasurable_snd] at hl
  exact hl

end Kpz.ModeExclusion.Microscopic
