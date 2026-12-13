import Kpz.Profile.ScatterExtension
import Kpz.LaxFamily.SectorChain
import Kpz.LaxFamily.PermInterchange

/-!
# Reading physical matrix entries of an auxiliary operator

The block-matrix algebra of the profile comparison is canonically the
algebra on the auxiliary basis times the physical basis. This identification
turns the exchange relation in that algebra into the entrywise identity
used by the coherent-state estimate.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily
open scoped Kronecker

namespace Kpz.Profile.Scatter

variable {d ι κ : Type} [Fintype d] [DecidableEq d] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

/-- Physical matrix indices come last in the Lax representation. -/
def flatten : Matrix d d (Matrix ι ι ℂ) ≃ₐ[ℂ] Matrix (ι × d) (ι × d) ℂ :=
  (Matrix.compAlgEquiv d ι ℂ ℂ).trans (Matrix.reindexAlgEquiv ℂ ℂ (Equiv.prodComm d ι))

lemma flatten_apply (A : Matrix d d (Matrix ι ι ℂ)) (x y : ι) (i j : d) :
    flatten A (x, i) (y, j) = A i j x y := rfl

lemma flatten_block (A : Matrix d d (Matrix ι ι ℂ)) (i j : d) :
    blkM (flatten A) i j = A i j := rfl

lemma flatten_expansion (A : Matrix d d (Matrix ι ι ℂ)) :
    flatten A = ∑ i, ∑ j, auxHom ι d (A i j) * siteHom ι d (Matrix.single i j 1) := by
  ext ⟨a, x⟩ ⟨b, y⟩
  simp only [flatten_apply, Matrix.sum_apply, auxHom_apply, siteHom_apply,
    ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, kronecker_apply, Matrix.single_apply]
  simp [ite_and]

lemma flatten_intertwines {U : Matrix ι ι ℂ} {A H : Matrix d d (Matrix ι ι ℂ)}
    (h : auxHom ι d U * flatten A = flatten H * auxHom ι d U) :
    Intertwines U A H := by
  intro i j
  have he := congrArg (fun M => blkM M i j) h
  simpa only [auxHom_apply, blkM_kron_mul, blkM_mul_kron, flatten_block] using he

lemma flatten_intertwines_pair {U : Matrix (ι × κ) (ι × κ) ℂ}
    {A H : Matrix d d (Matrix (ι × κ) (ι × κ) ℂ)}
    (h : emb12 U * rA (flatten A) = rA (flatten H) * emb12 U) :
    Intertwines U A H := by
  apply flatten_intertwines
  apply rA.injective
  rw [map_mul, map_mul, rA_auxHom, h]

lemma flatten_cross (X : Matrix d d (Matrix ι ι ℂ)) :
    rA (flatten ((auxHom ι κ).mapMatrix X)) = emb13 (κ := κ) (flatten X) := by
  ext ⟨a, b, i⟩ ⟨a', b', j⟩
  change (auxHom ι κ (X i j)) (a, b) (a', b') = _
  simp [emb13_apply, auxHom_apply, flatten_apply, Matrix.one_apply]

lemma flatten_last (X : Matrix d d (Matrix κ κ ℂ)) :
    rA (flatten ((siteHom ι κ).mapMatrix X)) = emb23 (ι := ι) (flatten X) := by
  ext ⟨a, b, i⟩ ⟨a', b', j⟩
  change (siteHom ι κ (X i j)) (a, b) (a', b') = _
  simp [emb23_apply, siteHom_apply, flatten_apply, Matrix.one_apply]

end Kpz.Profile.Scatter
