import Kpz.Profile.ScatterCrossTrace
import Kpz.Profile.WaveCutExact

/-!
# A scalar formula for the distance between exchanged pair charges

The exchange is unitary. For a common Hermitian probe the squared
distance is twice the difference between the single-pair second
moment and the real part of the mixed trace.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound Kpz.Rows.Gate

namespace Kpz.Profile.Scatter

open Braid

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {d a s : ℕ} [NeZero d] {x y : ℝ}

lemma discrepancy_square {W : Mat (ι × ι)} {Q : Mat ι} (hw : Wᴴ * W = 1) (hq : Qᴴ = Q) :
    normalizedHS (Cut.discrepancy W (auxHom ι ι Q) (siteHom ι ι Q))^2 =
      2 * ((tauA (Q * Q)).re - (tauA (Wᴴ * auxHom ι ι Q * W * siteHom ι ι Q)).re) := by
  rw [Cut.discrepancy,Cut.normalizedHS_sub_rev,normalizedHS_sub_sq,
    normalizedHS_conj (mul_eq_one_comm.mp hw),Cut.norm_site,Cut.norm_auxiliary,
    conjTranspose_mul,conjTranspose_mul,conjTranspose_auxHom,conjTranspose_conjTranspose,
    hq,normalizedHS_sq,hq]
  simp only [Matrix.mul_assoc]
  ring

namespace RectangleModule

variable (R : RectangleModule ι d a s) (ha₀ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s)
  {q : Mat (Fin d)}

def pairDistance (u : ℝ) (q : Mat (Fin d)) (x y : ℝ) :=
  normalizedHS (Cut.discrepancy (R.crossingUnitary ha₀ ha u u x y)
    (front ι (R.pairCharge q)) (back ι (R.pairCharge q)))

lemma pairDistance_nonneg (u : ℝ) (q : Mat (Fin d)) (x y : ℝ) :
    0 ≤ R.pairDistance ha₀ ha u q x y := normalizedHS_nonneg _

include hs in
lemma pairDistance_sq (u : ℝ) (hq : q.IsHermitian) (hx : |x| < 1) (hy : |y| < 1) :
    R.pairDistance ha₀ ha u q x y ^ 2 =
      2 * ((tauA (R.pairCharge q * R.pairCharge q)).re -
        (R.crossingTrace ha₀ ha u u x y q).re) := by
  rw [pairDistance,discrepancy_square (R.crossing_unitary ha₀ ha hs hx hy u u)
      (R.pairCharge_adjoint hq.eq), R.crossing_trace ha₀ ha hs hx hy]

end RectangleModule
end Kpz.Profile.Scatter
