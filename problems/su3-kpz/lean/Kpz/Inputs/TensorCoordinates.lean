import Mathlib.LinearAlgebra.TensorProduct.Matrix

open Matrix Module
open scoped TensorProduct Kronecker

namespace Kpz.Inputs

variable (R α β : Type*) [CommRing R] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- Expand product-indexed coordinates in the tensor product of the two coordinate bases. -/
noncomputable def tensorCoordinates : (α × β → R) ≃ₗ[R] (α → R) ⊗[R] (β → R) :=
  ((Pi.basisFun R α).tensorProduct (Pi.basisFun R β)).equivFun.symm

variable {R α β}

private theorem coordinate_mulVec {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup M] [Module R M] (b : Basis ι R M) (A : Matrix ι ι R) (v : ι → R) :
    b.equivFun.symm (A.mulVec v) = Matrix.toLin b b A (b.equivFun.symm v) := by
  rw [Matrix.toLin_apply, b.equivFun_symm_apply]
  apply Finset.sum_congr rfl
  intro j _
  have h : (b.repr (b.equivFun.symm v) : ι → R) = v := b.equivFun.apply_symm_apply v
  rw [h]

theorem tensorCoordinates_kronecker (A : Matrix α α R) (B : Matrix β β R) (v : α × β → R) :
    tensorCoordinates R α β ((A ⊗ₖ B).mulVec v) =
      TensorProduct.map (Matrix.toLin' A) (Matrix.toLin' B) (tensorCoordinates R α β v) := by
  let a := Pi.basisFun R α
  let b := Pi.basisFun R β
  let c := a.tensorProduct b
  have h : Matrix.toLin c c (A ⊗ₖ B) =
      TensorProduct.map (Matrix.toLin' A) (Matrix.toLin' B) := by
    simpa only [c, a, b, Matrix.toLin_eq_toLin'] using Matrix.toLin_kronecker a b a b A B
  rw [← h]
  exact coordinate_mulVec c (A ⊗ₖ B) v

theorem tensorCoordinates_kronecker_sum (A : Matrix α α R) (B : Matrix β β R)
    (v : α × β → R) :
    tensorCoordinates R α β ((A ⊗ₖ (1 : Matrix β β R) + (1 : Matrix α α R) ⊗ₖ B).mulVec v) =
      (TensorProduct.map (Matrix.toLin' A) (LinearMap.id : Module.End R (β → R)) +
        TensorProduct.map (LinearMap.id : Module.End R (α → R)) (Matrix.toLin' B)) (tensorCoordinates R α β v) := by
  rw [Matrix.add_mulVec, map_add, tensorCoordinates_kronecker, tensorCoordinates_kronecker]
  simp only [Matrix.toLin'_one, LinearMap.add_apply]

end Kpz.Inputs
