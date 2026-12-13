import Kpz.Profile.ScatterPairDistance
import Kpz.Profile.ScatterPairFactors
import Kpz.Profile.ScatterCrossCancellation
import Kpz.Profile.ScatterMiddleTrace

/-!
# Two commutators for the squared crossing distance

At equal rapidities the trace cancellation leaves one shifted
charge on the middle registers and the two reciprocal outer moves.
This formula keeps the small displacement in both factors.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Set Kpz.CurrentBound Kpz.Rows.Gate

namespace Kpz.Profile.Scatter

open Braid

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {d a s : ℕ} [NeZero d] {x y : ℝ}

lemma pair_shifts (hx : x ∈ Ico (0:ℝ) 1) (hy : y ∈ Ico (0:ℝ) 1) :
    |x| < 1 ∧ |y| < 1 ∧ |(x+y)/2| < 1 ∧ |(y-x)/2| < 1 := by
  simp only [abs_lt]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith [hx.1,hx.2,hy.1,hy.2]

lemma commutator_quadratic {L J D : Mat ι} {r B : ℝ}
    (h : r^2 = (tauA ((J*D-D*J)*(D*L-L*D))).re)
    (h₁ : normalizedHS (D*J-J*D) ≤ B) (h₂ : normalizedHS (D*L-L*D) ≤ B) :
    r ≤ B := by
  have hb := (normalizedHS_nonneg _).trans h₁
  rw [Cut.normalizedHS_sub_rev] at h₁
  have hr : r^2 ≤ B^2 := by
    rw [h,sq B]
    exact (Complex.re_le_norm _).trans ((norm_tauA_mul_le _ _).trans
      (mul_le_mul h₁ h₂ (normalizedHS_nonneg _) hb))
  exact le_of_sq_le_sq hr hb

namespace RectangleModule

variable (R : RectangleModule ι d a s) (ha₀ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s)
  {q : Mat (Fin d)}

include hs in
lemma pairDistance_cancellation (u : ℝ) (hq : q.IsHermitian)
    (hx : x ∈ Ico (0:ℝ) 1) (hy : y ∈ Ico (0:ℝ) 1) :
    let z := (x+y)/2
    let w := (y-x)/2
    let D := middle ι (R.shiftCharge ha₀ ha q z)
    let H := R.outerMove ha₀ ha w
    let J := R.outerMove ha₀ ha (-w)
    R.pairDistance ha₀ ha u q x y ^ 2 = (tauA ((J*D-D*J)*(D*H-H*D))).re := by
  obtain ⟨hx',hy',hz,hw⟩ := pair_shifts hx hy
  have h := crossing_cancellation (R.crossing_factors ha₀ ha u x y)
    (R.crossing_inverse ha₀ ha hx' hy' u u) (R.middleMove_inverse ha₀ ha hz)
    (R.outerMove_inverse ha₀ ha hw) (R.outerMove_commute ha₀ ha hw q)
    (R.middleMove_conjugate ha₀ ha hz q)
  rw [← map_mul (back ι),Cut.trace_site] at h
  dsimp only
  rw [R.pairDistance_sq ha₀ ha hs u hq hx' hy',← h,crossingTrace]
  norm_num [Complex.mul_re]

end RectangleModule
end Kpz.Profile.Scatter
