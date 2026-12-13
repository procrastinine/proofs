import Kpz.Profile.ScatterRTT

/-!
# Two site copies of a matrix of generators

We use two defining sites to compare the commutator of two
register actions at different sites with an interchange of the
two input indices.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset

namespace Kpz.Profile.Scatter.Recovery

variable {d A : Type} [Fintype d] [DecidableEq d] [Ring A]

def first (X : Matrix d d A) : Matrix (d × d) (d × d) A :=
  Matrix.of fun p q => if p.2 = q.2 then X p.1 q.1 else 0

def second (X : Matrix d d A) : Matrix (d × d) (d × d) A :=
  Matrix.of fun p q => if p.1 = q.1 then X p.2 q.2 else 0

def turn (D : Matrix (d × d) (d × d) A) : Matrix (d × d) (d × d) A :=
  Matrix.of fun p q => D p q.swap

lemma turn_apply (D : Matrix (d × d) (d × d) A) (i j k l : d) :
    turn D (i,k) (j,l) = D (i,k) (l,j) := rfl

lemma turn_turn (D : Matrix (d × d) (d × d) A) : turn (turn D) = D := by
  ext ⟨i,k⟩ ⟨j,l⟩
  rfl

lemma turn_mul (X D : Matrix (d × d) (d × d) A) :
    turn (X * D) = X * turn D := by
  ext ⟨i,k⟩ ⟨j,l⟩
  simp only [turn, Matrix.of_apply, Matrix.mul_apply]

lemma turn_smul [Algebra ℂ A] (c : ℂ) (D : Matrix (d × d) (d × d) A) :
    turn (c • D) = c • turn D := rfl

lemma first_mul (X : Matrix d d A) (D : Matrix (d × d) (d × d) A) (i j k l : d) :
    (first X * D) (i,k) (j,l) = ∑ m, X i m * D (m,k) (j,l) := by
  simp [first, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul]

lemma second_mul (X : Matrix d d A) (D : Matrix (d × d) (d × d) A) (i j k l : d) :
    (second X * D) (i,k) (j,l) = ∑ m, X k m * D (i,m) (j,l) := by
  simp [second, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul]

lemma first_add (X Y : Matrix d d A) : first (X + Y) = first X + first Y := by
  ext ⟨i,k⟩ ⟨j,l⟩
  by_cases h : k = l <;> simp [first, h]

lemma first_square [Algebra ℂ A] {X : Matrix d d A} {c : ℂ} (h : X * X = c • 1) :
    first X * first X = c • 1 := by
  ext ⟨i,k⟩ ⟨j,l⟩
  rw [first_mul]
  by_cases hk : k = l
  · subst l
    have he := congrArg (fun Z : Matrix d d A => Z i j) h
    simpa [first, Matrix.mul_apply, Matrix.one_apply] using he
  simp [first, hk]

lemma first_adj [StarRing A] (X : Matrix d d A) : (first X)ᴴ = first Xᴴ := by
  ext ⟨i,k⟩ ⟨j,l⟩
  by_cases h : k = l <;> simp [first, h, eq_comm]

lemma second_adj [StarRing A] (X : Matrix d d A) : (second X)ᴴ = second Xᴴ := by
  ext ⟨i,k⟩ ⟨j,l⟩
  by_cases h : i = j <;> simp [second, h, eq_comm]

def defect (X Y : Matrix d d A) := first X * second Y - second Y * first X

lemma defect_apply (X Y : Matrix d d A) (i j k l : d) :
    defect X Y (i,k) (j,l) = X i j * Y k l - Y k l * X i j := by
  rw [defect, Matrix.sub_apply, first_mul, second_mul]
  simp [first, second, mul_ite]

lemma defect_skew [StarRing A] {X Y : Matrix d d A} (hx : Xᴴ = X) (hy : Yᴴ = Y) :
    (defect X Y)ᴴ = -defect X Y := by
  rw [defect, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, first_adj,
    second_adj, hx, hy, neg_sub]

lemma independence {X Y : Matrix d d A} (h : defect X Y = 0) : Independent X Y := by
  intro i j k l
  apply sub_eq_zero.mp
  rw [← defect_apply, h, Matrix.zero_apply]

end Kpz.Profile.Scatter.Recovery
