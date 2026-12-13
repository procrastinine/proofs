import Kpz.Profile.ScatterStripRatio
import Kpz.Profile.ScatterCrossTrace

/-!
# Rationality of the mixed charge trace

After cancellation of the positive metrics the trace contains
eight elementary exchanges. Their denominators retain a common
pole separation in the real shift variable.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Set Kpz.Rows.Gate

namespace Kpz.Profile.Scatter

open Braid

def mixedDegree (d s : ℕ) := 8 * stripDegree d s

lemma mixedDegree_le (d s : ℕ) (hs : 1 ≤ s) : mixedDegree d s ≤ (64 + 32*d)*d*s^2 := by
  unfold mixedDegree stripDegree
  have he := poles_card d s
  have hh : (poles d s).card + 1 ≤ (4+2*d)*s := by nlinarith
  calc
    _ ≤ 8 * (2*(d*s)*((4+2*d)*s)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hh)
    _ = _ := by ring

namespace RectangleModule

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {d a s : ℕ} [NeZero d] {ε u v x : ℝ} (R : RectangleModule ι d a s)
  (ha₀ : 1 ≤ a) (ha : a < d)

lemma crossing_ratio (he : 0 < ε) (h : StripSeparation ε u v x) (hx : |x| < 1) :
    MatrixRatio (Ioo (-1) 1) ε (4 * stripDegree d s)
      (fun t => R.crossing ha₀ ha u v x t) := by
  have h₁ := R.strip_ratio_upper ha₀ ha he h hx
  have h₂ := R.strip_ratio_lower ha₀ ha he h hx
  have h₃ := R.strip_ratio_upper ha₀ ha he h.neg (by rwa [abs_neg])
  have h₄ := R.strip_ratio_lower ha₀ ha he h.neg (by rwa [abs_neg])
  rw [show 4*stripDegree d s = stripDegree d s + (stripDegree d s +
    (stripDegree d s + stripDegree d s)) by omega]
  simp only [crossing,lower_upper u]
  exact (h₂.extend (middle ι)).mul ((h₁.extend (front ι)).mul
    ((h₄.extend (back ι)).mul (h₃.extend (middle ι))))

lemma crossingReverse_ratio (he : 0 < ε) (h : StripSeparation ε u v x) (hx : |x| < 1) :
    MatrixRatio (Ioo (-1) 1) ε (4 * stripDegree d s)
      (fun t => R.crossingReverse ha₀ ha u v x t) := by
  have h₁ := R.strip_ratio_upper ha₀ ha he h hx
  have h₂ := R.strip_ratio_lower ha₀ ha he h hx
  have h₃ := R.strip_ratio_upper ha₀ ha he h.neg (by rwa [abs_neg])
  have h₄ := R.strip_ratio_lower ha₀ ha he h.neg (by rwa [abs_neg])
  rw [show 4*stripDegree d s = stripDegree d s + (stripDegree d s +
    (stripDegree d s + stripDegree d s)) by omega]
  simp only [crossingReverse,lower_upper u]
  exact ((h₃.extend (middle ι)).mul ((h₄.extend (front ι)).mul
    ((h₁.extend (back ι)).mul (h₂.extend (middle ι))))).adjoint

theorem crossingTrace_ratio (he : 0 < ε) (h : StripSeparation ε u v x) (hx : |x| < 1)
    (q : Mat (Fin d)) : LocalRatio (Ioo (-1) 1) ε (mixedDegree d s)
      (fun t => R.crossingTrace ha₀ ha u v x t q) := by
  let Q := back ι (R.pairCharge q)
  have hP := R.crossing_ratio ha₀ ha he h hx
  have hS := R.crossingReverse_ratio ha₀ ha he h hx
  rw [show mixedDegree d s = 4*stripDegree d s + 4*stripDegree d s by unfold mixedDegree; omega]
  exact (((hS.mul_right Q).mul hP).mul_right Q).trace (Fintype.card (Four ι):ℂ)⁻¹

end RectangleModule
end Kpz.Profile.Scatter
