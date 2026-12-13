import Kpz.Profile.CoherentTensor

/-!
# A single operator on the joint register

Splitting off the basis at one label turns the extension of a local
matrix into the auxiliary embedding. This description preserves its
algebra structure and identifies its coherent mean exactly.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset MeasureTheory Kpz.CurrentBound
open scoped Kronecker

namespace Kpz.Profile

variable {α : Type} [Fintype α] [DecidableEq α] (I : α → Type)
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

def localFactor (i : α) : Matrix (I i) (I i) ℂ →ₐ[ℂ] Matrix (∀ k, I k) (∀ k, I k) ℂ :=
  (Matrix.reindexAlgEquiv ℂ ℂ (Equiv.piSplitAt i I).symm).toAlgHom.comp (auxHom _ _)

lemma localFactor_adjoint (i : α) (A : Matrix (I i) (I i) ℂ) :
    (localFactor I i A)ᴴ = localFactor I i Aᴴ := by
  simp only [localFactor, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, coe_reindexAlgEquiv,
    conjTranspose_reindex, conjTranspose_auxHom]

lemma localFactor_tensor (i : α) (A : Matrix (I i) (I i) ℂ) :
    localFactor I i A = tensorMatrix (I := I) (Function.update (fun _ => 1) i A) := by
  ext x y
  rw [tensorMatrix, of_apply, Fintype.prod_eq_mul_prod_subtype_ne _ i, Function.update_self]
  let J : {k // k ≠ i} → Type := fun k => I k
  change A (x i) (y i) *
    (1 : Matrix (∀ k, J k) (∀ k, J k) ℂ) (fun k => x k) (fun k => y k) = _
  rw [← tensorMatrix_one (I := J)]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun k _ => by
    rw [Function.update_of_ne k.property])

lemma localFactor_moment (i : α) (A : Matrix (I i) (I i) ℂ)
    (P : ∀ k, Matrix (I k) (I k) ℂ) (hP : ∀ k, trace (P k) = 1) :
    trace (tensorMatrix P * localFactor I i A) = trace (P i * A) := by
  rw [localFactor_tensor, tensorMatrix_mul, trace_tensorMatrix, Fintype.prod_eq_single i,
    Function.update_self]
  intro k hk
  rw [Function.update_of_ne hk, Matrix.mul_one, hP]

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]
  [CompactSpace X] [OpensMeasurableSpace X]
  {ν : α → Measure X} [∀ i, IsProbabilityMeasure (ν i)]
  [OpensMeasurableSpace (α → X)]

lemma Coherent.tensor_moment (C : ∀ i, Coherent (I i) X (ν i))
    (p : α → X) (i : α) (A : Matrix (I i) (I i) ℂ) :
    trace ((Coherent.tensor C).proj p * localFactor I i A) = trace ((C i).proj (p i) * A) :=
  localFactor_moment I i A (fun k => (C k).proj (p k)) (fun k => (C k).tr _)

end Kpz.Profile
