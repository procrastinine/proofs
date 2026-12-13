import Kpz.Headline.TraceSeparation
import Kpz.Headline.StationaryResponse

/-!
# Separation from the stationary reference without a density hypothesis
-/

noncomputable section

open Set Filter Real Matrix
open scoped Topology

namespace Kpz.Headline

open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate
open Kpz.Profile.Schur.Rectangle Kpz.Profile.Schur.ComplexKernel Kpz.Profile.Painleve

variable {B : Static.Family} {d : ℕ}

theorem Static.Family.Timed.stationary [NeZero d] [NeZero (d-1)]
    (h : B.Timed) (hd : 10^250 ≤ d) :
    StationaryExclusion d := by
  have hl := Threshold.of_nat hd
  have hd' := Static.Family.dimension hl
  have m := B.model d hd'
  exact swap_chain_profile.stationary_of_height hd' m.hermitian m.nonzero m.traceless
    (fun _ hc x => h.height_tendsto hd' hc x) (CloseToColour.of_measurement h.effective hl)

/-- At each fixed dimension above the threshold, the two measurements
separate every width in the scaling limit and on late open chains. -/
theorem exchange_stationary_exclusion (hd : 10^250 ≤ d) : StationaryExclusion d := by
  have hd' := Static.Family.dimension (Threshold.of_nat hd)
  let : NeZero d := ⟨by omega⟩
  let : NeZero (d-1) := ⟨by omega⟩
  obtain ⟨B,h⟩ := Static.Family.timed
  exact h.stationary hd

variable {q : Matrix (Fin d) (Fin d) ℂ}

/-- For every sufficiently late time, a pair of first moments in the
finite open permutation chain rules out all proposed widths, including
widths chosen after the chain length and the time are known. -/
theorem exchange_finite_height_gap (hd : 10^250 ≤ d)
    (hh : qᴴ = q) (hn : q ≠ 0) (ht : trace q = 0) :
    ∀ᶠ N : ℝ in atTop, ∀ n : ℕ, 128*N^3 ≤ n → ∀ b : ℝ, 0 < b →
      0.0001465 < |finiteMoment q n N 0 - b*stationaryHeight 0| +
        |finiteMoment q n N (b*testPoint) - b*stationaryHeight testPoint| := by
  obtain ⟨_,_,_,_,_,h⟩ := exchange_stationary_exclusion hd
  exact (h q hh hn ht).2.2

/-- At any fixed width the rescaled first moments cannot converge to
the stationary KPZ height at every displacement. -/
theorem exchange_not_kpz (hd : 10^250 ≤ d)
    (hh : qᴴ = q) (hn : q ≠ 0) (ht : trace q = 0)
    (n : ℝ → ℕ) (hsize : ∀ᶠ N : ℝ in atTop, 128*N^3 ≤ n N)
    (b : ℝ) (hb : 0 < b) :
    ¬ ∀ x : ℝ, Tendsto (fun N => finiteMoment q (n N) N x) atTop
      (𝓝 (b * stationaryHeight (x/b))) := by
  obtain ⟨_,_,_,hg,_,h⟩ := exchange_stationary_exclusion hd
  intro he
  exact hg.no_fit (by norm_num) b hb
    (fun x => tendsto_nhds_unique ((h q hh hn ht).2.1 n hsize x) (he x))

end Kpz.Headline
