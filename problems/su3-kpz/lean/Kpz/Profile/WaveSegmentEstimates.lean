import Kpz.Profile.WaveSegmentBounds
import Kpz.Profile.WaveSquareFlagMoments

/-!
# The physical loop satisfies the matrix moment law

The pair of edge estimates follows from scalar diagonal moments by
testing a quotient on a uniform direction. Reversal of the flag at
the conjugate argument gives the corresponding inverse estimate.
-/

noncomputable section

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical

open Square Square.Rotation Square.Disk

theorem edge_bounds {n : ℕ} [NeZero n] {t : ℝ}
    (ht : 0 ≤ t) (hn : 1 < n) (m : ℕ) (w : ℝ) : EdgeBounds n m w t := by
  intro k l r s z hz U hlr hr hw
  exact segment s hn ht z hz U hlr hr hw

theorem norm_law (n : ℕ) [NeZero n] {t : ℝ} (ht : 0 ≤ t) :
    Square.Law (distributionAt n t) (Table.loop 1) t :=
  moment_of_edges ht (edge_bounds ht)

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical
