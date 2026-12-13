import Kpz.Profile.WaveExchangeWindow
import Kpz.Profile.WaveContactSplit
import Kpz.Profile.WaveContactInput
import Kpz.Profile.ScatterPairCancellation
import Kpz.Profile.ScatterPairFluctuation

/-!
# The exchange error for two nearby cuts
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Filter Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily
open scoped Matrix.Norms.L2Operator Topology Kronecker ComplexConjugate

namespace Kpz.Profile.Scatter

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] {d a s t : ℕ}


open Set Real Braid

variable [NeZero d] {x y w : ℝ}

private lemma distance_scalar (hd : 2 ≤ d) (hs : d ≤ s) (hx : 0 ≤ x) (hxy : x < y) (hy : y < 1)
    {r m : ℝ} (hr : 0 ≤ r)
    (h : r ≤ 8*m*√(18*log (2*(d:ℝ))*((y-x)/2)^2))
    (hm : m^2 ≤ 3136*d*|(x+y)/2|^2*(log (2*(s:ℝ)) + 1/(1-|(x+y)/2|)^2)) :
    r^2 ≤ 4*10^6*(d:ℝ)*log (2*d)*(log (2*(s:ℝ))*(y-x)^2 + Cut.Angle.ratio x y ^ 2) := by
  have hl := Chain.log_lower hd
  have hu := Chain.log_lower (hd.trans hs)
  have hz : |(x+y)/2| < 1 := by rw [abs_lt]; constructor <;> linarith
  have ht : |(x+y)/2|^2 ≤ 1 := pow_le_one₀ (abs_nonneg _) hz.le
  have hw : ((y-x)/2)^2 ≤ (y-x)^2 := by nlinarith [sq_nonneg (y-x)]
  have ha : (1/(1-|(x+y)/2|)^2)*((y-x)/2)^2 = Cut.Angle.ratio x y ^ 2 := by
    rw [abs_of_nonneg (by linarith : 0 ≤ (x+y)/2),Cut.Angle.ratio,
      show 1 - (x+y)/2 = (2-x-y)/2 by ring]
    simp only [div_pow]
    field_simp

  have hp := pow_le_pow_left₀ hr h 2
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_pow] at hp
  refine hp.trans ?_
  calc
    _ ≤ 8^2 * (3136*d*1*(log (2*(s:ℝ)) + 1/(1-|(x+y)/2|)^2)) *
        (18*log (2*d)*((y-x)/2)^2) := by
          gcongr
          exact hm.trans (by gcongr)
    _ = (8^2*3136*18)*(d:ℝ)*log (2*d)*
        (log (2*(s:ℝ))*((y-x)/2)^2 + Cut.Angle.ratio x y ^ 2) := by rw [← ha]; ring
    _ ≤ _ := by
      have hC : (8:ℝ)^2*3136*18 ≤ 4*10^6 := by norm_num
      exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC
          (Nat.cast_nonneg _)) (by positivity))
        (add_le_add_left (mul_le_mul_of_nonneg_left hw (by positivity)) _) (by positivity)
          (by positivity)

namespace RectangleModule

variable (R : RectangleModule ι d a s) (ha₀ : 1 ≤ a) (ha : a < d)

lemma outer_window (hd : 2 ≤ d) (hs : d ≤ s) (hw : |w| ≤ Chain.radius d s)
    (D : Mat (ι × ι)) :
    let H := R.outerMove ha₀ ha w
    normalizedHS (middle ι D * H - H * middle ι D) ≤
      8 * normalizedHS D * √(18*log (2*(d:ℝ))*w^2) := by
  have hv : |-w| ≤ Chain.radius d s := by rwa [abs_neg]
  have hm := R.strip_fluctuation ha₀ ha hd hs hv
  rw [neg_sq] at hm
  exact R.centered_outer_bound ha₀ ha (hw.trans (Chain.radius_bounds hd hs).2.1)
    (R.strip_operator ha₀ ha hd hs hw) (R.strip_operator ha₀ ha hd hs hv) (sqrt_nonneg _)
    (Real.le_sqrt_of_sq_le (R.strip_fluctuation ha₀ ha hd hs hw)) (Real.le_sqrt_of_sq_le hm) D

theorem pairDistance_window (hd : 2 ≤ d) (hs : d ≤ s)
    (u : ℝ) {q : Mat (Fin d)} (hq : q.IsHermitian) (htr : trace q = 0)
    (ht : trace (qᴴ*q) = d) (hx : 0 ≤ x) (hxy : x < y) (hy : y < 1)
    (hδ : y-x ≤ Chain.radius d s) :
    R.pairDistance ha₀ ha u q x y ^ 2 ≤
      4*10^6*(d:ℝ)*log (2*d)*(log (2*(s:ℝ))*(y-x)^2 + Cut.Angle.ratio x y ^ 2) := by
  let w := (y-x)/2
  let D := R.shiftCharge ha₀ ha q ((x+y)/2)
  have hw : |w| ≤ Chain.radius d s := by unfold w; rw [abs_le]; constructor <;> linarith
  have hv : |-w| ≤ Chain.radius d s := by rwa [abs_neg]
  have hp := R.outer_window ha₀ ha hd hs hw D
  have hm := R.outer_window ha₀ ha hd hs hv D
  rw [neg_sq] at hm
  have h₁ : x ∈ Ico (0:ℝ) 1 := ⟨hx,hxy.trans hy⟩
  have h₂ : y ∈ Ico (0:ℝ) 1 := ⟨hx.trans hxy.le,hy⟩
  have hu := R.pairDistance_cancellation ha₀ ha (by omega) u hq h₁ h₂
  exact distance_scalar hd hs hx hxy hy (R.pairDistance_nonneg ha₀ ha u q x y)
    (commutator_quadratic hu hm hp)
    (R.shiftCharge_split_sq ha₀ ha hd hs htr ht (pair_shifts h₁ h₂).2.2.1)

end RectangleModule


end Kpz.Profile.Scatter
