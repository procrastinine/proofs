import Kpz.Profile.ScatterPairCancellation
import Kpz.Profile.ScatterPairFluctuation

/-!
# A local metric estimate for pair charges

The bound is uniform in the two shifts, the rapidity and the width.
Only the threshold for applying this local estimate depends on the
individual representation. Subdivision will remove that threshold.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Set Kpz.LaxFamily
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

open Braid

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {n d a s : ℕ} [NeZero d] {x y : ℝ}

def localPairFactor (S : Kpz.LaxFamily.Setting n d) := 8 * chargeFactor d * fluctuationFactor S

lemma localPairFactor_nonneg (S : Kpz.LaxFamily.Setting n d) : 0 ≤ localPairFactor S :=
  mul_nonneg (mul_nonneg (by norm_num) (chargeFactor_nonneg d)) (fluctuationFactor_nonneg S)

lemma local_scalar (S : Kpz.LaxFamily.Setting n d) (hs : 1 ≤ s)
    (hx : x ∈ Ico (0:ℝ) 1) (hy : y ∈ Ico (0:ℝ) 1) (hxy : x ≤ y)
    {r b : ℝ} (hb : 0 ≤ b)
    (h : r ≤ chargeFactor d * logarithm s * b * |(x+y)/2| / (1-|(x+y)/2|)) :
    8*r*(fluctuationFactor S * logarithm s * |(y-x)/2|) ≤
      localPairFactor S * Real.log (2*(s:ℝ)) * b * ((y-x)/(1-y)) := by
  have hz := (pair_shifts hx hy).2.2.1
  have hs' := logarithm_nonneg s
  have hf := fluctuationFactor_nonneg S
  have hc := chargeFactor_nonneg d
  have hy' := sub_pos.mpr hy.2
  have he : 1-y ≤ 1-|(x+y)/2| := by
    rw [abs_of_nonneg (by linarith [hx.1,hy.1] : 0 ≤ (x+y)/2)]
    linarith
  have hr := h.trans (div_le_div₀ (by positivity : 0 ≤ chargeFactor d * logarithm s * b)
    (mul_le_of_le_one_right (by positivity) hz.le) hy' he)
  have hw : |(y-x)/2| ≤ y-x := by rw [abs_le]; constructor <;> linarith
  calc
    _ ≤ 8*(chargeFactor d * logarithm s * b / (1-y)) *
        (fluctuationFactor S * logarithm s * (y-x)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hr (by norm_num))
        (mul_le_mul_of_nonneg_left hw (by positivity)) (by positivity) (by positivity)
    _ = _ := by rw [localPairFactor, ← logarithm_sq hs]; ring

namespace RectangleModule

variable (R : RectangleModule ι d a s) (ha₀ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s)

include hs in
theorem pairDistance_local (S : Kpz.LaxFamily.Setting n d) (hS : IsDefiningSU S) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {x y : ℝ}, x ∈ Ico (0:ℝ) 1 → y ∈ Ico (0:ℝ) 1 → x ≤ y → y-x ≤ δ →
      ∀ (u : ℝ) (q : Mat (Fin d)), q.IsHermitian → trace q = 0 →
      R.pairDistance ha₀ ha u q x y ≤
        localPairFactor S * Real.log (2*(s:ℝ)) * ‖q‖ * ((y-x)/(1-y)) := by
  obtain ⟨δ,hδ,hδ',hn⟩ := R.near_zero_exchange ha₀ ha
  refine ⟨δ,hδ,?_⟩
  intro x y hx hy hxy hd u q hq htr
  let w := (y-x)/2
  let z := (x+y)/2
  let D := R.shiftCharge ha₀ ha q z
  have hw : |w| ≤ δ := by unfold w; rw [abs_le]; constructor <;> linarith
  have hw' : |-w| ≤ δ := by rwa [abs_neg]
  have hp := R.outer_commutator_bound ha₀ ha hs S hS (hw.trans hδ') (hn _ hw) (hn _ hw') D
  have hm := R.outer_commutator_bound ha₀ ha hs S hS (hw'.trans hδ') (hn _ hw')
    (hn _ (by rwa [neg_neg])) D
  rw [abs_neg] at hm
  have hd' := commutator_quadratic (R.pairDistance_cancellation ha₀ ha hs u hq hx hy) hm hp
  exact hd'.trans (local_scalar S hs hx hy hxy (norm_nonneg _)
    (R.shiftCharge_bound ha₀ ha hs htr (pair_shifts hx hy).2.2.1))

end RectangleModule
end Kpz.Profile.Scatter
