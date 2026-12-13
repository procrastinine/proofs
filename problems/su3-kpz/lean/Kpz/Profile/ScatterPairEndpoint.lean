import Kpz.Profile.ScatterPairDistance
import Kpz.Profile.ScatterMixedLipschitz

/-!
# Removing the logarithmic singularity at fusion

At first shift zero the poles stay half a unit from the real
parameter even at coincident rapidity. The mixed trace therefore
changes by a bounded amount across the final interval of length
s⁻¹⁰, exactly the reciprocal width power in the polynomial estimate.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Set
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

open Braid

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {d a s : ℕ} [NeZero d] {x y : ℝ}

lemma near_point (hs : 1 ≤ s) (hy : y ∈ Ico (0:ℝ) 1) :
    ∃ x ∈ Ico (0:ℝ) 1, |x-y| ≤ 1/(s:ℝ)^10 ∧
      -Real.log (1-x) ≤ 10*Real.log (2*(s:ℝ)) := by
  have h₁ : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have h₂ : 1 ≤ (s:ℝ)^10 := one_le_pow₀ h₁
  let r := 1/(s:ℝ)^10
  have hr : 0 < r := by dsimp [r]; positivity
  have hr' : r ≤ 1 := (div_le_self (by norm_num) h₂)
  let x := min y (1-r)
  have hx : x ≤ y := min_le_left _ _
  have h : x ≤ 1-r := min_le_right _ _
  refine ⟨x, ⟨le_min hy.1 (by linarith),hx.trans_lt hy.2⟩, ?_, ?_⟩
  · change |x-y| ≤ r
    rw [abs_of_nonpos (sub_nonpos.mpr hx)]
    have h' : y-r ≤ x := le_min (by linarith) (by linarith [hy.2])
    linarith
  have he := Real.log_le_log hr (show r ≤ 1-x by linarith)
  rw [show r = 1/(s:ℝ)^10 from rfl,one_div,Real.log_inv,Real.log_pow] at he
  have hu := Real.log_le_log (by linarith : 0 < (s:ℝ)) (show (s:ℝ) ≤ 2*s by linarith)
  norm_num at he
  linarith

lemma small_trace_error {b : ℝ} (_hb : 0 ≤ b) (hs : 1 ≤ s)
    (hd : |x-y| ≤ 1/(s:ℝ)^10) :
    mixedFactor d * s^10 * b^2 * |x-y| / (1/2) ≤ 2*mixedFactor d * b^2 := by
  have hf := mixedFactor_nonneg d
  have hn : (s:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by positivity))
    (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq ?_
  field_simp

namespace RectangleModule

variable (R : RectangleModule ι d a s) (ha₀ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s)
  {q : Mat (Fin d)}

include hs in
theorem pairDistance_end (u : ℝ) (hq : q.IsHermitian) (htr : trace q = 0)
    (hx : x ∈ Ico (0:ℝ) 1) (hy : y ∈ Ico (0:ℝ) 1) (hd : |x-y| ≤ 1/(s:ℝ)^10) :
    R.pairDistance ha₀ ha u q 0 y ≤ R.pairDistance ha₀ ha u q 0 x +
      2 * Real.sqrt (mixedFactor d) * ‖q‖ := by
  have h₀ : |(0:ℝ)| < 1 := by norm_num
  have hx' : |x| < 1 := by rw [abs_of_nonneg hx.1]; exact hx.2
  have hy' : |y| < 1 := by rw [abs_of_nonneg hy.1]; exact hy.2
  have h₁ := (R.crossingTrace_lipschitz ha₀ ha hs (u := u) (v := u) h₀ hx hy
    (ε := 1/2) (by norm_num) (by norm_num) (Or.inr (by norm_num)) htr).trans
    (small_trace_error (norm_nonneg _) hs hd)
  have h₂ := (Complex.re_le_norm _).trans h₁
  rw [Complex.sub_re] at h₂
  have he : R.pairDistance ha₀ ha u q 0 y ^ 2 ≤ R.pairDistance ha₀ ha u q 0 x ^ 2 +
      (2 * Real.sqrt (mixedFactor d) * ‖q‖)^2 := by
    rw [R.pairDistance_sq ha₀ ha hs u hq h₀ hy',R.pairDistance_sq ha₀ ha hs u hq h₀ hx',
      mul_pow,mul_pow,Real.sq_sqrt (mixedFactor_nonneg d)]
    linarith
  have hp := R.pairDistance_nonneg ha₀ ha u q 0 x
  have hq' : 0 ≤ 2 * Real.sqrt (mixedFactor d) * ‖q‖ := by positivity
  exact le_of_sq_le_sq (he.trans (by nlinarith [mul_nonneg hp hq'])) (by positivity)

end RectangleModule
end Kpz.Profile.Scatter
