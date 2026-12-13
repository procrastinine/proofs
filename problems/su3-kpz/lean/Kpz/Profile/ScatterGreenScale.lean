import Kpz.Profile.ScatterCellModel

/-!
# Exact rescaling on the two sides of a cell

Both Green functions have the same dependence on the combination
M+|u|. The mesh appears only in the shifted denominators and in the
degree-two numerator of the discrete function.
-/

noncomputable section

open Set Real

namespace Kpz.Profile.Scatter.Cell

lemma rational_scale (j : Fin 2) (z w A B M V : ℝ) (hv : 0 < V) :
    rational j (M ^ 2 * z) (V * w) (V ^ 2 * A) (V ^ 2 * B) =
      M ^ 2 / V ^ (4 + j.val) * rational j z w A B := by
  fin_cases j <;>
    norm_num [rational, div_eq_mul_inv, mul_inv_rev, inv_pow] <;> field_simp

variable {M : ℝ} (hm : 0 < M)

include hm

lemma scale_denominator (x z b u : ℝ) :
    denominator (M * x + b) u =
      (M + |u|) ^ 2 * scaledDen b (x, z, M⁻¹, direction M u) := by
  have hv : 0 < M + |u| := by positivity
  simp only [denominator, scaledDen, direction]
  field_simp

lemma scale_continuum (x z b u : ℝ) :
    denominator (M * x) u =
      (M + |u|) ^ 2 * scaledDen b (x, z, 0, direction M u) := by
  have hv : 0 < M + |u| := by positivity
  simp only [denominator, scaledDen, direction, mul_zero, add_zero]
  field_simp

lemma widthGreen_scale (d a : ℕ) (j : Fin 2) (x z u : ℝ) :
    widthGreen d a j (M * x) u =
      M ^ 2 / (M + |u|) ^ (4 + j.val) * model d a j (x, z, M⁻¹, direction M u) := by
  have hv : 0 < M + |u| := by positivity
  have hn : M * x * (M * x + d) / (2 * π * d) =
      M ^ 2 * (x * (x + d * M⁻¹) / (2 * π * d)) := by
    rw [← mul_div_assoc]
    congr 1
    field_simp
  rw [widthGreen, add_sub_assoc, add_assoc (M * x), scale_denominator hm x z,
    scale_denominator hm x z, hn, model, ← rational_scale _ _ _ _ _ _ _ hv]
  simp only [direction, mul_div_cancel₀ _ hv.ne']

lemma continuumGreen_scale (d a : ℕ) (j : Fin 2) (x z u : ℝ) :
    continuumGreen d j (M * x) u =
      M ^ 2 / (M + |u|) ^ (4 + j.val) * model d a j (x, z, 0, direction M u) := by
  have hv : 0 < M + |u| := by positivity
  rw [model, ← rational_scale _ _ _ _ _ _ _ hv, ← scale_continuum hm, ← scale_continuum hm]
  simp only [continuumGreen, direction, mul_div_cancel₀ _ hv.ne', mul_zero, add_zero, mul_pow,
    ← mul_div_assoc, ← sq]

end Kpz.Profile.Scatter.Cell
