import Kpz.ModeExclusion.CountingReadings

/-!
# Passage through the thermodynamic limit followed by the scaling limit
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

namespace Kpz.ModeExclusion.Counting

variable {ι : Type*} {l : Filter ι} [l.NeBot] {P : ι → ProbabilityMeasure ℝ}
  {Q : ProbabilityMeasure ℝ} {r k : ℕ} {C R : ℝ}

lemma outer_limit {a : ℕ × ℕ → ℝ} {c : ℕ → ℝ} {y : ℝ}
    (h : Tendsto a ((atTop : Filter ℕ).curry atTop) (𝓝 y))
    (hc : ∀ n, Tendsto (fun m => a (n,m)) atTop (𝓝 (c n))) :
    Tendsto c atTop (𝓝 y) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have he := (eventually_curry_iff.mp ((Metric.tendsto_nhds.mp h) (ε/2) (by positivity)))
  filter_upwards [he] with n hn
  exact lt_of_le_of_lt (le_of_tendsto ((hc n).dist tendsto_const_nhds)
    (hn.mono fun _ hk => hk.le)) (by linarith)

theorem ordered {M : ℕ → ℕ → Measure (ℝ × ℝ)} [∀ n m, IsProbabilityMeasure (M n m)]
    {c : ℕ → ℝ} (hi : ∀ n m, ∀ f : ℝ × ℝ → ℝ, Integrable f (M n m))
    (hb : ∀ᶠ n in atTop, ∀ᶠ m in atTop,
      raw (M n m) Prod.fst 6 ≤ 16 ∧ raw (M n m) Prod.snd 6 ≤ 16)
    (hc : ∀ n, Tendsto (fun m => cumulant (M n m) difference) atTop (𝓝 (c n)))
    (hw : Tendsto (fun p => readings (M p.1 p.2)) ((atTop : Filter ℕ).curry atTop) (𝓝 Q)) :
    Tendsto c atTop (𝓝 (cumulant (Q : Measure ℝ) id)) := by
  have he : ∀ᶠ p in (atTop : Filter ℕ).curry atTop, Budget 6 2048 (readings (M p.1 p.2)) := by
    rw [eventually_curry_iff]
    filter_upwards [hb] with n hn
    filter_upwards [hn] with m hm
    exact readings_bound (hi n m) hm.1 hm.2
  have : ((atTop : Filter ℕ).curry (atTop : Filter ℕ)).NeBot := by
    constructor
    intro h
    have hf : ∀ᶠ _ in (atTop : Filter ℕ).curry (atTop : Filter ℕ), False := by simp [h]
    obtain ⟨_,h'⟩ := (eventually_curry_iff.mp hf).exists
    exact h'.exists.choose_spec
  refine outer_limit (cumulant_limit hw he) (fun n => ?_)
  exact (hc n).congr (fun m => (readings_cumulant (M n m)).symm)

end Kpz.ModeExclusion.Counting
