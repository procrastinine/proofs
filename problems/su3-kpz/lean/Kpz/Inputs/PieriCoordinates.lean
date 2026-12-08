import Kpz.Inputs.TensorCoordinates
import Kpz.Inputs.PieriCasimir
import Kpz.Lax.Model
import Kpz.CurrentBound.Concrete
import Kpz.Rows.Finite.Interchange

/-! Transport the KPZ total generators and their Casimirs into tensor coordinates. -/
noncomputable section
attribute [local instance 100] LieRing.ofAssociativeRing
open Kpz.Lax Matrix Module Polynomial
open scoped TensorProduct Kronecker

namespace Kpz.Inputs

open Kpz.CurrentBound Kpz.Rows.Finite

variable {α β M N : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

def matrixTransport (e : (α → ℂ) ≃ₗ[ℂ] M) : Matrix α α ℂ ≃ₐ[ℂ] Module.End ℂ M :=
  Matrix.toLinAlgEquiv'.trans (e.conjAlgEquiv ℂ)

theorem matrixTransport_apply (e : (α → ℂ) ≃ₗ[ℂ] M) (A : Matrix α α ℂ) (v : α → ℂ) :
    matrixTransport e A (e v) = e (A.mulVec v) := by
  change e ((Matrix.toLin' A) (e.symm (e v))) = _
  rw [e.symm_apply_apply, Matrix.toLin'_apply]

def coordTensor (e : (α → ℂ) ≃ₗ[ℂ] M) (f : (β → ℂ) ≃ₗ[ℂ] N) :
    (α × β → ℂ) ≃ₗ[ℂ] M ⊗[ℂ] N :=
  (tensorCoordinates ℂ α β).trans (TensorProduct.congr e f)

theorem coordTensor_aux (e : (α → ℂ) ≃ₗ[ℂ] M) (f : (β → ℂ) ≃ₗ[ℂ] N) (A : Matrix α α ℂ) :
    matrixTransport (coordTensor e f) (auxHom α β A) =
      TensorProduct.map (matrixTransport e A) (LinearMap.id (R := ℂ) (M := N)) := by
  apply LinearMap.ext
  intro w
  obtain ⟨v, rfl⟩ := (coordTensor e f).surjective w
  rw [matrixTransport_apply, auxHom_apply]
  simp only [coordTensor, LinearEquiv.trans_apply, tensorCoordinates_kronecker, Matrix.toLin'_one]
  generalize tensorCoordinates ℂ α β v = u
  induction u using TensorProduct.inductionOn with
  | tmul x y => simp [Matrix.toLin'_apply, matrixTransport_apply]
  | add x y hx hy => simp [hx, hy]

theorem coordTensor_generator {d : ℕ} [LieRingModule (Gl d) M] [LieModule ℂ (Gl d) M]
    [LieRingModule (Gl d) N] [LieModule ℂ (Gl d) N]
    (e : (α → ℂ) ≃ₗ[ℂ] M) (f : (β → ℂ) ≃ₗ[ℂ] N) (a b : Fin d)
    (A : Matrix α α ℂ) (B : Matrix β β ℂ)
    (he : ∀ v, e (A.mulVec v) = ⁅Matrix.single a b (1:ℂ), e v⁆)
    (hf : ∀ v, f (B.mulVec v) = ⁅Matrix.single a b (1:ℂ), f v⁆)
    (v : α × β → ℂ) :
    coordTensor e f ((auxHom α β A + siteHom α β B).mulVec v) =
      ⁅Matrix.single a b (1:ℂ), coordTensor e f v⁆ := by
  rw [auxHom_apply, siteHom_apply]
  simp only [coordTensor, LinearEquiv.trans_apply, tensorCoordinates_kronecker_sum]
  generalize tensorCoordinates ℂ α β v = u
  induction u using TensorProduct.inductionOn with
  | tmul x y => simp [Matrix.toLin'_apply, TensorProduct.LieModule.lie_tmul_right, he, hf]
  | add x y hx hy => simp only [map_add, lie_add, hx, hy]

theorem matrixTransport_casimir {d : ℕ} [LieRingModule (Gl d) M] [LieModule ℂ (Gl d) M]
    (e : (α → ℂ) ≃ₗ[ℂ] M) (g : Fin d → Fin d → Matrix α α ℂ)
    (h : ∀ a b v, e ((g a b).mulVec v) = ⁅Matrix.single a b (1:ℂ), e v⁆) :
    matrixTransport e (icCas g) = casimirOp d M := by
  apply LinearMap.ext
  intro x
  obtain ⟨v, rfl⟩ := e.surjective x
  rw [matrixTransport_apply, casimirOp_apply]
  simp only [icCas, sum_mulVec', map_sum, ← Matrix.mulVec_mulVec, h]

end Kpz.Inputs
