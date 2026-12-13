import Kpz.Profile.ScatterGapParameters
import Kpz.Profile.ScatterAdjacentWeights
import Kpz.Profile.ScatterPairCharge

/-!
# A traceless tensor representing each paired charge

Subtracting the average of the diagonal blocks gives an adjoint
tensor. Its contraction with every traceless physical probe is
unchanged, and its size is bounded in terms of the width.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Kpz.CurrentBound Kpz.LaxFamily Kpz.Rows
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

open Gap

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {d a s : ℕ} [NeZero d]

namespace RectangleModule

variable (R : RectangleModule ι d a s) (ha : a < d)

def chargeCenter (d a s : ℕ) : ℝ := (2 * weightMass d (s+a) a - d * ((s:ℝ)+a)) / d

include ha in
lemma chargeCenter_le : |chargeCenter d a s| ≤ 2 * halfWidth a s := by
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have h₁ : (a:ℝ)*s ≤ d*(s:ℝ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast ha.le) (by positivity)
  rw [chargeCenter, abs_div, abs_of_pos hd, div_le_iff₀ hd, weightMass, halfWidth]
  push_cast
  exact abs_le.mpr ⟨by nlinarith [(Nat.cast_nonneg (α := ℝ) s)], by nlinarith⟩

def chargeTensor := R.pairZ - (chargeCenter d a s : ℂ) • 1

include ha in
lemma chargeTensor_size (i : Index d) : ‖Gap.block R.chargeTensor i‖ ≤ 4 * halfWidth a s := by
  refine (norm_block R.chargeTensor _ _).trans ?_
  rw [chargeTensor, map_sub, map_smul, map_one]
  refine (norm_sub_le _ _).trans ((add_le_add (R.totalSpin_norm ha) (le_refl _)).trans ?_)
  rw [norm_smul, norm_one, mul_one, Complex.norm_real, Real.norm_eq_abs]
  linarith [chargeCenter_le (s := s) ha]

include ha in
lemma chargeTensor_covariant (u : ℝ) : Covariant (R.shiftedSpin u) R.chargeTensor := by
  constructor
  · have hb := (R.shifted_RTT ha.le 0).linear
    exact (hb.sub (Brackets.one.smul _)).left_scalar _
  · simp only [chargeTensor, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
    rw [R.pairZ_diagonal ha, smul_smul, chargeCenter]
    push_cast
    have hd : (d:ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
    rw [mul_div_cancel₀ _ hd, sub_self]
  rw [chargeTensor, pairZ, Matrix.conjTranspose_sub, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one, twoPoint_adjoint (R.pairA_quadratic ha.le),
    twoPoint_adjoint (R.pairB_quadratic ha.le), Complex.star_def, Complex.conj_ofReal]

lemma chargeTensor_contract {q : Matrix (Fin d) (Fin d) ℂ} (htq : trace q = 0) :
    contract q R.chargeTensor = R.pairCharge q := by
  rw [chargeTensor, contract_sub, contract_smul, contract_one, htq, zero_smul, smul_zero,
    sub_zero, R.pairZ_eq, contract_sub, contract_smul, contract_one, htq, zero_smul, smul_zero,
    sub_zero, pairAction, diagonalAction, pairCharge]
  have h (A B : Tensor (ι × ι) d) :
      contract q (A + B) = contract q A + contract q B := by
    simp only [contract, Matrix.add_apply, smul_add, sum_add_distrib]
  rw [h, contract_map, contract_map]
  rfl

end RectangleModule

end Kpz.Profile.Scatter
