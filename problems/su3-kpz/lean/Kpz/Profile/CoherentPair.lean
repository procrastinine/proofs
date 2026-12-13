import Kpz.Profile.CoherentSite

/-!
# Interchanges supported on two labels

After the two selected coordinates are moved to the front of the register,
their intertwiner acts by the auxiliary embedding. Every other coordinate
belongs to the complementary tensor factor, so it commutes with the
intertwiner exactly.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Kpz.CurrentBound
open scoped Kronecker

namespace Kpz.Profile

variable {α : Type} [Fintype α] [DecidableEq α] (I : α → Type)
  [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)] {i j k : α}

abbrev Other (h : i ≠ j) := {u : {v : α // v ≠ i} // u ≠ ⟨j, h.symm⟩}
abbrev Rest (h : i ≠ j) := ∀ u : Other h, I u.1.1

lemma Other.ne_left (h : i ≠ j) (u : Other h) : u.val.val ≠ i := u.val.property

lemma Other.ne_right (h : i ≠ j) (u : Other h) : u.val.val ≠ j :=
  fun e => u.property (Subtype.ext e)

def pairSplit (h : i ≠ j) : (∀ k, I k) ≃ (I i × I j) × Rest I h :=
  ((Equiv.piSplitAt i I).trans ((Equiv.refl (I i)).prodCongr
    (Equiv.piSplitAt ⟨j, h.symm⟩ (fun t : {v // v ≠ i} => I t.val)))).trans
    (Equiv.prodAssoc _ _ _).symm

def pairReindex (h : i ≠ j) :
    Matrix ((I i × I j) × Rest I h) ((I i × I j) × Rest I h) ℂ ≃ₐ[ℂ]
      Matrix (∀ k, I k) (∀ k, I k) ℂ :=
  Matrix.reindexAlgEquiv ℂ ℂ (pairSplit I h).symm

lemma pairReindex_tensor (h : i ≠ j) (A : ∀ k, Matrix (I k) (I k) ℂ) :
    tensorMatrix A = pairReindex I h
      ((A i ⊗ₖ A j) ⊗ₖ tensorMatrix (I := fun u : Other h => I u.1.1) (fun u => A u.1.1)) := by
  ext x y
  rw [tensorMatrix, of_apply, Fintype.prod_eq_mul_prod_subtype_ne _ i,
    Fintype.prod_eq_mul_prod_subtype_ne _ (⟨j, h.symm⟩ : {v // v ≠ i}), ← mul_assoc]
  rfl

def pairHom (h : i ≠ j) :
    Matrix (I i × I j) (I i × I j) ℂ →ₐ[ℂ] Matrix (∀ k, I k) (∀ k, I k) ℂ :=
  (pairReindex I h).toAlgHom.comp (auxHom _ _)

lemma pairHom_adjoint (h : i ≠ j) (U : Matrix (I i × I j) (I i × I j) ℂ) :
    (pairHom I h U)ᴴ = pairHom I h Uᴴ := by
  simp only [pairHom, pairReindex, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, coe_reindexAlgEquiv,
    conjTranspose_reindex, conjTranspose_auxHom]

lemma pairHom_left (h : i ≠ j) (A : Matrix (I i) (I i) ℂ) :
    pairHom I h (auxHom (I i) (I j) A) = localFactor I i A := by
  rw [localFactor_tensor, pairReindex_tensor I h, Function.update_self,
    Function.update_of_ne h.symm]
  simp only [Function.update_of_ne (Other.ne_left h _), tensorMatrix_one]
  rfl

lemma pairHom_right (h : i ≠ j) (A : Matrix (I j) (I j) ℂ) :
    pairHom I h (siteHom (I i) (I j) A) = localFactor I j A := by
  rw [localFactor_tensor, pairReindex_tensor I h, Function.update_self,
    Function.update_of_ne h]
  simp only [Function.update_of_ne (Other.ne_right h _), tensorMatrix_one]
  rfl

lemma pairHom_other (h : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (U : Matrix (I i × I j) (I i × I j) ℂ) (A : Matrix (I k) (I k) ℂ) :
    pairHom I h U * localFactor I k A = localFactor I k A * pairHom I h U := by
  rw [localFactor_tensor, pairReindex_tensor I h, Function.update_of_ne hki.symm,
    Function.update_of_ne hkj.symm, Matrix.one_kronecker_one]
  simp only [pairHom, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ← map_mul]
  exact congrArg (pairReindex I h) (aux_site_comm U _)

def pairUnitary (h : i ≠ j) (U : unitaryGroup (I i × I j) ℂ) :
    unitaryGroup (∀ k, I k) ℂ :=
  ⟨pairHom I h U.val, by
    have hu := Matrix.mem_unitaryGroup_iff'.mp U.property
    rw [Matrix.star_eq_conjTranspose] at hu
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, pairHom_adjoint, ← map_mul,
      hu, map_one]⟩

end Kpz.Profile
