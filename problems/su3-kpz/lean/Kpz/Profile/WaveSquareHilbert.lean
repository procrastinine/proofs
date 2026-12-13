module

public import Kpz.Profile.WaveSquareAdjoint

/-!
# The Hilbert–Schmidt ideal on the circle

Left multiplication acts separately on each column. Taking the adjoint
turns the resulting estimates and inner-product identities into those
for right multiplication.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace ENNReal lp

namespace Kpz.Profile.UniformColour.Certificate.Square.Circle

open Schur

namespace Columns

variable (A : Op Space) (X Y : Columns)

lemma left_sum : Summable (fun i => ‖A (X i)‖^2) ∧
    ∑' i, ‖A (X i)‖^2 ≤ ‖A‖^2 * ‖X‖^2 := by
  have h := (sum_norm X).summable.mul_left (‖A‖^2)
  have he (i : ℤ) : ‖A (X i)‖^2 ≤ ‖A‖^2 * ‖X i‖^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) 2
  have hs := Summable.of_nonneg_of_le (fun i => sq_nonneg _) he h
  exact ⟨hs,(hs.tsum_le_tsum he h).trans_eq ((sum_norm X).mul_left _).tsum_eq⟩

def left : Columns := ⟨fun i => A (X i),square_summable (left_sum A X).1⟩

lemma op_left : op (left A X) = A * op X := by
  apply ext_basis
  intro i
  change op (left A X) (basis i) = A (op X (basis i))
  rw [op_basis,op_basis]
  rfl

lemma norm_left : ‖left A X‖ ≤ ‖A‖ * ‖X‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow,← (sum_norm _).tsum_eq]
  exact (left_sum A X).2

lemma inner_left : ⟪X,left A Y⟫_ℝ = ⟪left (star A) X,Y⟫_ℝ := by
  have he (U V : Columns) : ⟪U,V⟫_ℝ = (⟪U,V⟫_ℂ).re :=
    (real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two U V).trans
      (re_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two
        (𝕜:=ℂ) U V).symm
  rw [he,he,lp.inner_eq_tsum,lp.inner_eq_tsum]
  congr 1
  apply tsum_congr
  intro i
  change ⟪X i,A (Y i)⟫_ℂ = ⟪star A (X i),Y i⟫_ℂ
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]

def right : Columns := adjoint (left (star A) (adjoint X))

lemma op_right : op (right A X) = op X * A := by
  rw [right,op_adjoint,op_left,op_adjoint,star_mul,star_star,star_star]

lemma norm_right : ‖right A X‖ ≤ ‖X‖ * ‖A‖ := by
  rw [right,adjoint_norm,mul_comm]
  simpa only [norm_star,adjoint_norm] using norm_left (star A) (adjoint X)

lemma inner_right : ⟪X,right A Y⟫_ℝ = ⟪right (star A) X,Y⟫_ℝ := by
  rw [← adjoint_inner X,← adjoint_inner _ Y,right,right,
    adjoint_adjoint,adjoint_adjoint,inner_left]

end Columns

def ideal : HilbertIdeal Columns (Op Space) where
  op := Columns.inclusion.toLinearMap.restrictScalars ℝ
  faithful := Columns.faithful
  bound := Columns.bound
  left := Columns.left
  right := Columns.right
  op_left := Columns.op_left
  op_right := Columns.op_right
  norm_left := Columns.norm_left
  norm_right := Columns.norm_right
  adjoint_left := Columns.inner_left
  adjoint_right := Columns.inner_right

lemma ideal_basis (X : Columns) (i : ℤ) : ideal.op X (basis i) = X i := Columns.op_basis X i

end Kpz.Profile.UniformColour.Certificate.Square.Circle
