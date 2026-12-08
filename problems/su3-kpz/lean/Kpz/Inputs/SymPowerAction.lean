import Mathlib.Analysis.Complex.Basic
import TauCeti.Algebra.Lie.Matrix.Single

/-! Extending the matrix unit action to the full general linear Lie algebra. -/

noncomputable section
attribute [local instance 100] LieRing.ofAssociativeRing
open Finset Matrix

namespace Kpz.Inputs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {L : Type*} [LieRing L] [LieAlgebra ℂ L]

/-- Linear extension of a family indexed by the matrix units. -/
def glLinear (E : ι → ι → L) : Matrix ι ι ℂ →ₗ[ℂ] L where
  toFun X := ∑ a, ∑ b, X a b • E a b
  map_add' X Y := by simp [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c X := by simp [Matrix.smul_apply, mul_smul, Finset.smul_sum]

@[simp] theorem glLinear_single (E : ι → ι → L) (i j : ι) (x : ℂ) :
    glLinear E (Matrix.single i j x) = x • E i j := by
  classical
  simp [glLinear, Matrix.single_apply, ite_smul, ← Fintype.sum_prod_type', ← Prod.mk_inj]

/-- Matrix units satisfying the commutation relations give a Lie algebra homomorphism. -/
def glAction (E : ι → ι → L)
    (h : ∀ a b c e, ⁅E a b, E c e⁆ =
      (if b = c then E a e else 0) - (if e = a then E c b else 0)) :
    Matrix ι ι ℂ →ₗ⁅ℂ⁆ L where
  __ := glLinear E
  map_lie' {X Y} := by
    change glLinear E ⁅X, Y⁆ = ⁅glLinear E X, glLinear E Y⁆
    induction X using Matrix.induction_on' with
    | h_zero => simp
    | h_add p q hp hq => simp [add_lie, hp, hq]
    | h_std_basis a b x =>
      induction Y using Matrix.induction_on' with
      | h_zero => simp
      | h_add p q hp hq => simp [lie_add, hp, hq]
      | h_std_basis c e y =>
        rw [Matrix.lie_single_single, map_sub, glLinear_single, glLinear_single, lie_smul,
          smul_lie, h, smul_sub, smul_sub]
        split_ifs <;> simp [smul_smul, mul_comm]

@[simp] theorem glAction_single (E : ι → ι → L) (h) (a b : ι) :
    glAction E h (Matrix.single a b 1) = E a b := by
  change glLinear E _ = _
  simp

end Kpz.Inputs
