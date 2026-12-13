module

public import Mbl.Retention.Sites
public import Mbl.Counting.Retention

/-!
# A uniform lower bound for single-site memory

The hypothesis is a joint law for each finite collection of blocks.
Only the transfer probabilities, the fourth moment bound and the bound
on single-site correlations need to be common to these laws. In
particular the laws can be obtained by separate limits in volume.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace Mbl.Retention

universe u

/-- A finite array of k blocks of length n with the two measurements
and the transfers across the cuts between and on either side of them.
M bounds the correlations for a single site. Positivity for differences
is the part of the time averaging used to compare them with a block. -/
structure Experiment (k n : ℕ) (D : ℝ) (p : ℝ → ℝ) (M : ℝ) where
  Ω : Type u
  [meas : MeasurableSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  X : Fin (k+1) → Ω → ℝ
  Z : Fin k × Fin n → Ω → ℝ
  Z' : Fin k × Fin n → Ω → ℝ
  measurable : ∀ i, Measurable (X i)
  stationary : ∀ i r, μ.real {ω | |X i ω| ≤ r} = p r
  continuity : ∀ᵐ ω ∂μ, ∀ j : Fin k,
    total Z' j ω - total Z j ω = X j.succ ω - X j.castSucc ω
  initial : SiteLaw μ Z
  final : SiteLaw μ Z'
  fourth : ∀ i, ∫ ω, (Z i ω)^4 ∂μ ≤ 1+D^2
  single : ∀ i, ∫ ω, Z i ω * Z' i ω ∂μ ≤ M
  difference : ∀ i j, 0 ≤ ∫ ω, (Z i ω - Z j ω) * (Z' i ω - Z' j ω) ∂μ

variable {D ε M : ℝ} {p : ℝ → ℝ}

/-- The finite joint laws suffice for every scale of the probability estimate. -/
theorem control_of_site_laws (hD : 0 ≤ D) (hD2 : 2 ≤ D^2)
    (h : ∀ k n : ℕ, 0 < k → 0 < n → Nonempty (Experiment.{u} k n D p M)) :
    Counting.Retention.Control D p M := by
  intro k n R K B hk hn _ hB hRK hK
  obtain ⟨e⟩ := h k n hk hn
  let _ := e.meas
  let _ := e.prob
  exact bound_of_site_laws hk hn hD hD2 hB hRK hK e.measurable e.stationary
    e.continuity e.initial e.final e.fourth e.single e.difference

/-- If at least one half plus ε of the transfer distribution lies in
[-R,R], the single-site memory is at least c/(1+R)². The same positive c
works for every such distribution with the indicated moment bound. -/
theorem spin_memory (hD : 0 ≤ D) (hD2 : 2 ≤ D^2) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ {p : ℝ → ℝ} {M R : ℝ}, 0 ≤ R →
      (∀ k n : ℕ, 0 < k → 0 < n → Nonempty (Experiment.{u} k n D p M)) →
      1/2 + ε ≤ p R → c / (1+R)^2 ≤ M := by
  obtain ⟨c,hc,hmem⟩ := Counting.Retention.linear_memory hD he he'
  refine ⟨c,hc,?_⟩
  intro p M R hR h hp
  obtain ⟨e⟩ := h 1 1 one_pos one_pos
  let _ := e.meas
  let _ := e.prob
  refine hmem hR ?_ ?_ ?_ (control_of_site_laws hD hD2 h) hp
  · intro a b hab
    rw [← e.stationary 0 a, ← e.stationary 0 b]
    exact measureReal_mono (fun _ hω => le_trans hω hab)
  · intro a
    rw [← e.stationary 0 a]
    exact measureReal_nonneg
  · intro a
    rw [← e.stationary 0 a]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

end Mbl.Retention
