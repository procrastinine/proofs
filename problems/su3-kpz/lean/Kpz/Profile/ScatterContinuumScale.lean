import Kpz.Profile.ScatterWeights

/-!
# Homogeneity of the continuum intensity

Changing the scale of the two derivatives cancels the quadratic
numerator of the Green function. The height drops out at zero mesh.
-/

noncomputable section

open Set Real
open scoped ContDiff

namespace Kpz.Profile.Scatter.Cell

variable {d a : ℕ} {ε r : ℝ}

lemma continuumGreen_smooth (d : ℕ) (j : Fin 2) (hr : 0 < r) (v : ℝ) :
    ContDiffAt ℝ ∞ (fun t => continuumGreen d j t v) r := by
  have he := denominator_pos hr v
  have hf : ContDiffAt ℝ ∞ (fun t => denominator t v) r := by unfold denominator; fun_prop
  have hg : ContDiffAt ℝ ∞ (fun t : ℝ => t ^ 2 / (2 * π * d)) r := by fun_prop
  unfold continuumGreen rational
  refine (hg.div (hf.mul hf) (mul_pos he he).ne').mul ?_
  split_ifs
  · exact contDiffAt_const
  exact contDiffAt_const.mul ((hf.inv he.ne').add (hf.inv he.ne'))

lemma continuumWeight_scale (C : Cutoff) (hd : 1 ≤ d) (ha : 1 ≤ a) (j : Fin 2)
    (he : 0 < ε) {y : ℝ} (hy : y ∈ Icc (1/4) 3) (v : ℝ) :
    continuumWeight C d j ε (ε * y) v =
      limitValue (weighted C d a j) y (direction ε v) / (ε + |v|) ^ (4 + j.val) := by
  let g := fun r => (C.atScale ε r - C.atScale ε (ε * y)) * continuumGreen d j r v
  have h : (fun t => g (ε * t)) =
      fun t => ε ^ 2 / (ε + |v|) ^ (4 + j.val) *
        weighted C d a j (t, y, 0, direction ε v) := by
    funext t
    dsimp only [g]
    rw [continuumGreen_scale he d a j t y v, C.scale_mul he, C.scale_mul he, weighted]
    ring
  have hz : 0 < ε * y := mul_pos he (by linarith [hy.1])
  have h' : deriv (deriv g) (ε * y) = continuumWeight C d j ε (ε * y) v :=
    centered_derivative (C.scale_smooth ε).contDiffAt (continuumGreen_smooth d j hz v)
  have hp : (y, y, (0 : ℝ), direction ε v) ∈ region directions :=
    ⟨hy, hy, ⟨le_rfl, by norm_num⟩, direction_mem he v⟩
  have hg := congrArg (fun f => deriv (deriv f) y) h
  rw [second_scale, h', deriv_const_mul_field', deriv_const_mul_field,
    second_slice (weighted_smooth C hd ha j hp)] at hg
  apply mul_left_cancel₀ (pow_ne_zero 2 he.ne')
  rw [hg, limitValue]
  ring

end Kpz.Profile.Scatter.Cell
