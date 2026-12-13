import Kpz.Profile.ScatterPairAction

/-!
# Adding one defining site

The contraction of a covariant array of generators with a defining
site commutes with the diagonal action. Slicing the last tensor index
gives the ordinary matrix product rule for its components.
-/

noncomputable section

open Matrix Kpz.CurrentBound Kpz.Lax
open scoped Kronecker

namespace Kpz.Profile.Scatter

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
  {X Y : Matrix (Fin d) (Fin d) (Matrix ι ι ℂ)}

def definingSite (d : ℕ) : Matrix (Fin d) (Fin d) (Matrix (Fin d) (Fin d) ℂ) :=
  Matrix.of fun i j => Matrix.single j i 1

lemma site_bracket (d : ℕ) : Brackets (definingSite d) (definingSite d) := by
  intro i j k l
  simp only [definingSite, of_apply]
  congr 1
  · by_cases h : i = l
    · subst l
      rw [Matrix.single_mul_single_same, one_mul, ite_eq_left rfl]
    rw [Matrix.single_mul_single_of_ne _ _ _ _ h, ite_eq_right h]
  by_cases h : k = j
  · subst j
    rw [Matrix.single_mul_single_same, one_mul, ite_eq_left rfl]
  rw [Matrix.single_mul_single_of_ne _ _ _ _ h, ite_eq_right h]

lemma site_star (d : ℕ) : (definingSite d)ᴴ = definingSite d := by
  ext i j : 1
  change (Matrix.single i j (1 : ℂ))ᴴ = Matrix.single j i 1
  simp

def totalAction (X : Matrix (Fin d) (Fin d) (Matrix ι ι ℂ)) :=
  diagonalAction X (definingSite d)

lemma total_bracket (hx : Brackets X X) :
    Brackets (totalAction X) (totalAction X) :=
  diagonalAction_bracket hx (site_bracket _)

lemma total_star (hx : Xᴴ = X) : (totalAction X)ᴴ = totalAction X :=
  diagonalAction_star hx (site_star _)

lemma total_flatten (i j : Fin d) :
    totalAction X i j = flatten
      (diagonal (fun _ : Fin d => X i j) + Matrix.single j i 1) := by
  rw [map_add, totalAction, diagonalAction_apply]
  congr 1
  · ext ⟨p,k⟩ ⟨q,l⟩
    by_cases h : k = l <;> simp [auxHom_apply, flatten_apply, h]
  ext ⟨p,k⟩ ⟨q,l⟩
  by_cases h : j = k <;> by_cases g : i = l <;>
    simp [siteHom_apply, definingSite, flatten_apply, h, g]

lemma total_commute (h : Brackets X Y) (i j : Fin d) :
    Commute (totalAction X i j) (flatten Y) := by
  rw [commute_iff_eq, total_flatten, ← map_mul, ← map_mul]
  apply congrArg flatten
  ext k l : 1
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.add_apply, Matrix.add_apply, diagonal_mul, mul_diagonal]
  have h₁ : (Matrix.single j i (1 : Matrix ι ι ℂ) * Y) k l = if k = j then Y i l else 0 := by
    by_cases hk : k = j
    · subst k
      rw [Matrix.single_mul_apply_same, one_mul, ite_eq_left rfl]
    rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hk, ite_eq_right hk]
  have h₂ : (Y * Matrix.single j i (1 : Matrix ι ι ℂ)) k l = if i = l then Y k j else 0 := by
    by_cases hl : i = l
    · subst l
      rw [Matrix.mul_single_apply_same, mul_one, ite_eq_left rfl]
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ (Ne.symm hl), ite_eq_right hl]
  rw [h₁, h₂]
  exact (sub_eq_sub_iff_add_eq_add.mp (h i j k l)).trans (add_comm _ _)

def siteComponent (i : Fin d) : (ι × Fin d → ℂ) →ₗ[ℂ] (ι → ℂ) where
  toFun v r := v (r, i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma component_flatten (X : Matrix (Fin d) (Fin d) (Matrix ι ι ℂ)) (i : Fin d)
    (v : ι × Fin d → ℂ) :
    siteComponent i (flatten X *ᵥ v) = ∑ j, X i j *ᵥ siteComponent j v := by
  funext r
  simp only [siteComponent, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct,
    Finset.sum_apply, Fintype.sum_prod_type, flatten_apply]
  rw [Finset.sum_comm]

lemma component_action (X : Matrix (Fin d) (Fin d) (Matrix ι ι ℂ)) (i j k : Fin d)
    (v : ι × Fin d → ℂ) :
    siteComponent k (totalAction X i j *ᵥ v) =
      X i j *ᵥ siteComponent k v + if k = j then siteComponent i v else 0 := by
  rw [total_flatten, map_add, add_mulVec, map_add, component_flatten, component_flatten]
  have hm (b : Prop) [Decidable b] (A : Matrix ι ι ℂ) (u : ι → ℂ) :
      (if b then A else 0) *ᵥ u = if b then A *ᵥ u else 0 := by split_ifs <;> simp
  by_cases h : j = k
  · subst k
    simp [diagonal_apply, Matrix.single_apply, hm]
  simp [diagonal_apply, hm, h, Ne.symm h]

end Kpz.Profile.Scatter
