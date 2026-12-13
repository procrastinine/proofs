import Kpz.Profile.ScatterAdjacentSplit
import Kpz.Profile.ScatterFluctuation
import Kpz.Profile.LimitProjection

/-!
# Measuring the coefficients of the two adjacent products

For a fixed off-diagonal generator the quadratic trace form is
additive under tensor product. This one test distinguishes the
horizontal and vertical products without a dimension formula.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.Rows.Gate Kpz.CurrentBound Kpz.LaxFamily
open scoped Kronecker

namespace Kpz.Profile.Scatter

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] {d a s b t : ℕ} [NeZero d]

lemma Pencil.consistent_square (P : Pencil (Fin d) (Matrix ι ι ℂ))
    (Q : Pencil (Fin d) (Matrix κ κ ℂ)) (i j : Fin d) :
    P.Consistent Q (P.S i j * P.S j i) (Q.S i j * Q.S j i) := by
  intro U hu
  rw [← Matrix.mul_assoc, hu.linear, Matrix.mul_assoc, hu.linear, Matrix.mul_assoc]

lemma mixed_zero {M : Matrix ι ι ℂ} (h : trace M = 0) (N : Matrix κ κ ℂ) :
    tauA (auxHom ι κ M * siteHom ι κ N) = 0 := by
  rw [tauA, auxHom_apply, siteHom_apply, ← mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul, trace_kronecker, h, zero_mul, mul_zero]

namespace RectangleModule

variable (A : RectangleModule ι d a s) (B : RectangleModule κ d b t)

lemma cross_zero (ha : a ≤ d) {i j : Fin d} (hij : i ≠ j) :
    trace (A.X i j) = 0 := by
  rw [← A.action_unit]
  exact A.trace_action_zero ha (trace_single_eq_of_ne _ _ _ hij.symm)

lemma cross_variance (hd : 2 ≤ d) (ha : a ≤ d) {i j : Fin d} (hij : i ≠ j) :
    tauA (A.X i j * A.X j i) = (traceFactor d a s:ℂ) := by
  change ntr _ = _
  rw [A.entry_pair i j hij, A.slope_value ha i j hij hd, ite_eq_right hij, add_zero]

lemma tensor_offdiag {i j : Fin d} (hij : i ≠ j) :
    (A.tensorPencil B).S i j = auxHom ι κ (A.X i j) + siteHom ι κ (B.X i j) := by
  change auxHom ι κ (A.centered i j) + siteHom ι κ (B.centered i j) = _
  simp [centered, Matrix.one_apply_ne hij]

lemma tensor_variance (hd : 2 ≤ d) (ha : a ≤ d) (hb : b ≤ d) {i j : Fin d} (hij : i ≠ j) :
    tauA ((A.tensorPencil B).S i j * (A.tensorPencil B).S j i) =
      (traceFactor d a s:ℂ) + traceFactor d b t := by
  rw [A.tensor_offdiag B hij, A.tensor_offdiag B hij.symm, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_add, tauA_add, tauA_add, tauA_add, ← aux_site_comm (A.X j i) (B.X i j),
    mixed_zero (A.cross_zero ha hij), mixed_zero (A.cross_zero ha hij.symm),
    ← map_mul (auxHom ι κ), ← map_mul (siteHom ι κ), Cut.trace_auxiliary, Cut.trace_site,
    A.cross_variance hd ha hij, B.cross_variance hd hb hij, add_zero, zero_add]

lemma adjacent_variance (ha₀ : 1 ≤ a) (ha : a < d) {i j : Fin d} (hij : i ≠ j) :
    tauA (A.adjacentPencil.S i j * A.adjacentPencil.S j i) = 2 * (traceFactor d a s:ℂ) := by
  have he : A.adjacentPencil.S = (A.tensorPencil A).S := A.plus_minus_sum
  rw [he, A.tensor_variance A (by omega) ha.le ha.le hij, two_mul]

end RectangleModule

end Kpz.Profile.Scatter
