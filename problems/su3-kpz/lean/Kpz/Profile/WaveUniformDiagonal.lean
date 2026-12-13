module

public import Kpz.Profile.WaveUniformQR
public import Kpz.Profile.WaveUniformGroups

/-!
# Induced maps on successive quotients of a flag

For a matrix preserving the flag, retaining its diagonal blocks
gives its action on the direct sum of the successive quotients.
This operation preserves products and inverses on the algebra of
matrices preserving the flag.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory OrderDual

namespace Kpz.Profile.UniformColour.Certificate.Angular

variable {n t : ℕ} {X Y : SquareMatrix n}

lemma unit_det (h : Xᴴ * X = 1) : X.det ≠ 0 := by
  have hh := unitary_det h
  exact fun he => by simp [he] at hh

lemma unit_det_adjoint (h : Xᴴ * X = 1) : Xᴴ.det ≠ 0 := by
  rw [det_conjTranspose]
  exact star_ne_zero.mpr (unit_det h)

lemma upper_inverse {α : Type*} [LinearOrder α] {b : Fin n → α}
    (h : X.BlockTriangular b) : X⁻¹.BlockTriangular b := by
  by_cases hh : IsUnit X.det
  · obtain ⟨hi⟩ := ((Matrix.isUnit_iff_isUnit_det _).mpr hh).nonempty_invertible
    exact blockTriangular_inv_of_blockTriangular h
  rw [nonsing_inv_apply_not_isUnit X hh]
  exact blockTriangular_zero

lemma lower_adjoint {α : Type*} [LinearOrder α] {b : Fin n → α}
    (h : X.BlockTriangular b) : Xᴴ.BlockTriangular (toDual ∘ b) := by
  intro i j hij
  change b i < b j at hij
  rw [conjTranspose_apply,h hij,star_zero]

namespace Groups

variable (P : Groups n t)

def blocks (X : SquareMatrix n) : SquareMatrix n := Matrix.of fun i j =>
  if P.label i = P.label j then X i j else 0

lemma blocks_one : P.blocks 1 = 1 := by
  ext i j
  by_cases hi : i = j
  · subst j
    simp [blocks]
  simp [blocks,hi]

lemma blocks_adjoint (X : SquareMatrix n) : P.blocks Xᴴ = (P.blocks X)ᴴ := by
  ext i j
  by_cases hi : P.label i = P.label j
  · simp [blocks,hi]
  simp [blocks,hi,Ne.symm hi]

lemma blocks_diagonal (h : ∀ i j, P.label i = P.label j →
    X i j = if i = j then 1 else 0) : P.blocks X = 1 := by
  ext i j
  by_cases hi : P.label i = P.label j
  · rw [blocks,of_apply,ite_eq_left hi,h i j hi,Matrix.one_apply]
  rw [blocks,of_apply,ite_eq_right hi,one_apply_ne (fun h => hi (congrArg _ h))]

lemma blocks_mono (hp : Monotone P.label) (h : X.BlockTriangular id) :
    X.BlockTriangular P.label := by
  intro i j hij
  exact h (lt_of_not_ge fun hz => hij.not_ge (hp hz))

lemma blocks_mul (hx : X.BlockTriangular P.label) (hy : Y.BlockTriangular P.label) :
    P.blocks (X * Y) = P.blocks X * P.blocks Y := by
  ext i j
  rw [blocks,of_apply,Matrix.mul_apply,Matrix.mul_apply]
  by_cases hi : P.label i = P.label j
  · rw [ite_eq_left hi]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rcases lt_trichotomy (P.label l) (P.label j) with ht|ht|ht
    · simp [blocks,hx (ht.trans_eq hi.symm),ht.ne,hi]
    · simp [blocks,hi,ht]
    simp [blocks,hy ht,ht.ne',hi]
  rw [ite_eq_right hi]
  refine (Finset.sum_eq_zero fun l _ => ?_).symm
  by_cases hl : P.label i = P.label l
  · simp [blocks,show P.label l ≠ P.label j from fun h => hi (hl.trans h)]
  simp [blocks,hl]

lemma blocks_inverse (hx : X.BlockTriangular P.label) (hd : X.det ≠ 0) :
    P.blocks X⁻¹ = (P.blocks X)⁻¹ := by
  symm
  apply Matrix.inv_eq_left_inv
  rw [← P.blocks_mul (upper_inverse hx) hx,nonsing_inv_mul X (isUnit_iff_ne_zero.mpr hd),
    blocks_one]

lemma blocks_det (hx : X.BlockTriangular P.label) (hd : X.det ≠ 0) :
    (P.blocks X).det ≠ 0 := by
  have he : P.blocks X * P.blocks X⁻¹ = 1 := by
    rw [← P.blocks_mul hx (upper_inverse hx),mul_nonsing_inv X (isUnit_iff_ne_zero.mpr hd),
      blocks_one]
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (IsUnit.of_mul_eq_one _ he))

lemma blocks_eq (hu : X.BlockTriangular P.label)
    (hl : X.BlockTriangular (toDual ∘ P.label)) : P.blocks X = X := by
  ext i j
  rcases lt_trichotomy (P.label i) (P.label j) with hi|hi|hi
  · rw [blocks,of_apply,ite_eq_right hi.ne,hl hi]
  · rw [blocks,of_apply,ite_eq_left hi]
  rw [blocks,of_apply,ite_eq_right hi.ne',hu hi]

lemma blocks_commute (X : SquareMatrix n) (f : Fin t → ℂ) :
    diagonal (f ∘ P.label) * P.blocks X = P.blocks X * diagonal (f ∘ P.label) := by
  ext i j
  rw [diagonal_mul,mul_diagonal,blocks,of_apply]
  by_cases hi : P.label i = P.label j <;> simp [hi,mul_comm]

end Groups

end Kpz.Profile.UniformColour.Certificate.Angular
