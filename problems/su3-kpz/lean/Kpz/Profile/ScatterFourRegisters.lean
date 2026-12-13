import Kpz.Profile.ScatterHolomorphicRLL
import Kpz.Profile.ScatterSites

/-!
# The three adjacent pairs in a register of length four

Numbering the register positions from left to right, a single
permutation brings the middle pair into positions one and two.
Conjugating by this permutation defines the middle embedding and
the embedding on the two outside registers.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound

namespace Kpz.Profile.Scatter.Braid

abbrev Four (ι : Type) := (ι × ι) × (ι × ι)
abbrev Mat (ι : Type) := Matrix ι ι ℂ

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def move (ι : Type) : Four ι ≃ Four ι where
  toFun p := ((p.2.1,p.1.1),(p.1.2,p.2.2))
  invFun p := ((p.1.2,p.2.1),(p.1.1,p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

abbrev front (ι : Type) [Fintype ι] [DecidableEq ι] := auxHom (ι × ι) (ι × ι)
abbrev back (ι : Type) [Fintype ι] [DecidableEq ι] := siteHom (ι × ι) (ι × ι)

def middle (ι : Type) [Fintype ι] [DecidableEq ι] : Mat (ι × ι) →ₐ[ℂ] Mat (Four ι) :=
  (Matrix.reindexAlgEquiv ℂ ℂ (move ι)).toAlgHom.comp (front ι)

def outside (ι : Type) [Fintype ι] [DecidableEq ι] : Mat (ι × ι) →ₐ[ℂ] Mat (Four ι) :=
  (Matrix.reindexAlgEquiv ℂ ℂ (move ι)).toAlgHom.comp (back ι)

lemma middle_adj (A : Mat (ι × ι)) : (middle ι A)ᴴ = middle ι Aᴴ := by
  change ((Matrix.reindex (move ι) (move ι) (front ι A)))ᴴ =
    Matrix.reindex (move ι) (move ι) (front ι Aᴴ)
  rw [← conjTranspose_auxHom]
  rfl

lemma middle_outside (A B : Mat (ι × ι)) : Commute (middle ι A) (outside ι B) :=
  Commute.map (aux_site_comm A B) (Matrix.reindexAlgEquiv ℂ ℂ (move ι))

lemma middle_apply (A : Mat (ι × ι)) (a b c e i j k l : ι) :
    middle ι A ((a,b),(c,e)) ((i,j),(k,l)) = A (b,c) (j,k) * (1:Mat (ι × ι)) (a,e) (i,l) := by
  change auxHom _ _ A ((b,c),(a,e)) ((j,k),(i,l)) = _
  rw [auxHom_apply, kronecker_apply]

lemma outside_apply (A : Mat (ι × ι)) (a b c e i j k l : ι) :
    outside ι A ((a,b),(c,e)) ((i,j),(k,l)) = (1:Mat (ι × ι)) (b,c) (j,k) * A (a,e) (i,l) := by
  change siteHom _ _ A ((b,c),(a,e)) ((j,k),(i,l)) = _
  rw [siteHom_apply, kronecker_apply]

lemma first_slot (A : Mat ι) : outside ι (auxHom ι ι A) = front ι (auxHom ι ι A) := by
  ext ⟨⟨a,b⟩,⟨c,e⟩⟩ ⟨⟨i,j⟩,⟨k,l⟩⟩
  rw [outside_apply, front]
  simp only [auxHom_apply, kronecker_apply, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

lemma second_slot (A : Mat ι) : middle ι (auxHom ι ι A) = front ι (siteHom ι ι A) := by
  ext ⟨⟨a,b⟩,⟨c,e⟩⟩ ⟨⟨i,j⟩,⟨k,l⟩⟩
  rw [middle_apply, front]
  simp only [auxHom_apply, siteHom_apply, kronecker_apply, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

lemma third_slot (A : Mat ι) : middle ι (siteHom ι ι A) = back ι (auxHom ι ι A) := by
  ext ⟨⟨a,b⟩,⟨c,e⟩⟩ ⟨⟨i,j⟩,⟨k,l⟩⟩
  rw [middle_apply, back]
  simp only [auxHom_apply, siteHom_apply, kronecker_apply, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

lemma fourth_slot (A : Mat ι) : outside ι (siteHom ι ι A) = back ι (siteHom ι ι A) := by
  ext ⟨⟨a,b⟩,⟨c,e⟩⟩ ⟨⟨i,j⟩,⟨k,l⟩⟩
  rw [outside_apply, back]
  simp only [siteHom_apply, kronecker_apply, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

lemma middle_vector (A : Mat (ι × ι)) (x y z w : ι → ℂ) :
    (middle ι A) *ᵥ pairVector (pairVector x y) (pairVector z w) =
      (pairVector (A *ᵥ pairVector y z) (pairVector x w)) ∘ (move ι).symm := by
  change (auxHom _ _ A).submatrix (move ι).symm (move ι).symm *ᵥ _ = _
  rw [Matrix.submatrix_mulVec_equiv]
  have he : (pairVector (pairVector x y) (pairVector z w)) ∘ (move ι).symm.symm =
      pairVector (pairVector y z) (pairVector x w) := by
    funext ⟨⟨a,b⟩,⟨c,e⟩⟩
    change x c * y a * (z b * w e) = y a * z b * (x c * w e)
    ring
  rw [he, pairVector_aux]

lemma middle_fixed {A : Mat (ι × ι)} {x : ι → ℂ}
    (h : A *ᵥ pairVector x x = pairVector x x) :
    middle ι A *ᵥ pairVector (pairVector x x) (pairVector x x) =
      pairVector (pairVector x x) (pairVector x x) := by
  rw [middle_vector, h]
  funext ⟨⟨a,b⟩,⟨c,e⟩⟩
  change x b * x c * (x a * x e) = x a * x b * (x c * x e)
  ring

end Kpz.Profile.Scatter.Braid
