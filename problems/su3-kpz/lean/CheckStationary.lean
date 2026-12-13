import Kpz.Headline.TraceStationary

/-!
# The stationary height test written directly in finite traces

The comparison holds on finite chains at all sufficiently large times.
A trial width may depend on the size and the time. This check spells out
the two observables without using the cut or the rectangle formalism.
-/

open Filter Matrix
open scoped Topology

namespace Kpz.Headline

open Kpz.Profile.Painleve

noncomputable section

variable {d : ℕ} (q : Matrix (Fin d) (Fin d) ℂ)

private def shiftedMoment (n : ℕ) (N x : ℝ) : ℝ :=
  (∑ j ∈ Finset.Icc (-(n:ℤ)) n,
    (↑|x-(j:ℝ)/N^2| : ℂ) * correlation q n (N^3) j).re

example (hd : 10^250 ≤ d) (hh : qᴴ = q) (hn : q ≠ 0) (ht : trace q = 0) :
    ∀ᶠ N : ℝ in atTop, ∀ n : ℕ, 128*N^3 ≤ n → ∀ b : ℝ, 0 < b →
      let p : ℝ := 805276134781629/1000000000000000
      0.0001465 < |shiftedMoment q n N 0 - b*stationaryHeight 0| +
        |shiftedMoment q n N (b*p) - b*stationaryHeight p| :=
  exchange_finite_height_gap hd hh hn ht

example (hd : 10^250 ≤ d) (hh : qᴴ = q) (hn : q ≠ 0) (ht : trace q = 0)
    (n : ℝ → ℕ) (hsize : ∀ᶠ N : ℝ in atTop, 128*N^3 ≤ n N)
    (b : ℝ) (hb : 0 < b) :
    ¬ ∀ x : ℝ, Tendsto (fun N => shiftedMoment q (n N) N x) atTop
      (𝓝 (b * stationaryHeight (x/b))) :=
  exchange_not_kpz hd hh hn ht n hsize b hb

example (x : ℝ) (hx : 0 ≤ x) : ∃! v, ReferenceIntegral 1 x v := by
  exact ⟨stationaryHeight x, stationaryHeight_spec hx,
    fun _ h => h.unique (stationaryHeight_spec hx)⟩

end

end Kpz.Headline

#print axioms Kpz.Headline.exchange_not_kpz
#print axioms Kpz.Headline.exchange_stationary_exclusion
#print axioms Kpz.Headline.exchange_finite_height_gap
#print axioms Kpz.Headline.exchange_timed_separation
#print axioms Kpz.Profile.Painleve.stationaryHeight_spec
#print axioms Kpz.Profile.Painleve.ReferenceIntegral.unique
