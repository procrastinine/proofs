import Kpz.Profile.ScatterRTT

/-!
# Recovering covariance from a quadratic monodromy

A transposed matrix-unit bracket says that the register action plus
the opposite site action commutes with a block matrix. If the linear
coefficient is invertible, covariance of the constant coefficient
therefore gives covariance of either factor of scalar square.
-/

noncomputable section

open Matrix Finset

namespace Kpz.Profile.Scatter

variable {d A : Type} [Fintype d] [DecidableEq d] [Ring A]

namespace Recovery

lemma scalar_left (x : A) (M : Matrix d d A) (i j : d) :
    (scalar d x * M) i j = x * M i j := by
  rw [scalar_apply, diagonal_mul]

lemma scalar_right (x : A) (M : Matrix d d A) (i j : d) :
    (M * scalar d x) i j = M i j * x := by
  rw [scalar_apply, mul_diagonal]

lemma unit_left (M : Matrix d d A) (i j k l : d) :
    (single j i (1 : A) * M) k l = if k = j then M i l else 0 := by
  by_cases h : k = j
  · subst k
    rw [single_mul_apply_same, one_mul, ite_eq_left rfl]
  simp [Matrix.mul_apply, h, Ne.symm h]

lemma unit_right (M : Matrix d d A) (i j k l : d) :
    (M * single j i (1 : A)) k l = if i = l then M k j else 0 := by
  by_cases h : i = l
  · subst i
    rw [mul_single_apply_same, mul_one, ite_eq_left rfl]
  simp [Matrix.mul_apply, h]

lemma unit_middle (M N : Matrix d d A) (i j k l : d) :
    (M * single j i (1 : A) * N) k l = M k j * N i l := by
  rw [Matrix.mul_apply]
  simp only [unit_right, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]

def diagonalSite (M : Matrix d d A) (i j : d) := scalar d (M i j) + single j i (1 : A)

lemma covariance {M N : Matrix d d A} :
    Brackets M N ↔ ∀ i j, Commute (diagonalSite M i j) N := by
  constructor
  · intro h i j
    apply Matrix.ext
    intro k l
    rw [diagonalSite, Matrix.add_mul, Matrix.mul_add, Matrix.add_apply, Matrix.add_apply,
      scalar_left, scalar_right, unit_left, unit_right]
    exact (sub_eq_sub_iff_add_eq_add.mp (h i j k l)).trans (add_comm _ _)
  intro h i j k l
  have he := congrArg (fun Z : Matrix d d A => Z k l) (h i j).eq
  dsimp only [diagonalSite] at he
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.add_apply, Matrix.add_apply,
    scalar_left, scalar_right, unit_left, unit_right] at he
  exact sub_eq_sub_iff_add_eq_add.mpr (he.trans (add_comm _ _))

end Recovery

omit [Fintype d] in
lemma Brackets.flip {S C : Matrix d d A} (h : Brackets S C) :
    ∀ i j k l, C i j * S k l - S k l * C i j =
      (if i = l then C k j else 0) - (if k = j then C i l else 0) := by
  intro i j k l
  rw [← neg_sub, h, neg_sub]

namespace RTT

open Recovery

variable {S C X Y : Matrix d d A}

lemma mixed_matrix (h : RTT S C) (i j : d) :
    scalar d (C i j) * S - S * scalar d (C i j) = C * single j i (1 : A) - single j i (1 : A) * C := by
  ext k l
  rw [Matrix.sub_apply, Matrix.sub_apply, scalar_left, scalar_right, unit_left, unit_right]
  exact h.mixed.flip i j k l

lemma constant_matrix (h : RTT S C) (i j : d) :
    scalar d (C i j) * C - C * scalar d (C i j) =
      C * single j i (1 : A) * S - S * single j i (1 : A) * C := by
  ext k l
  rw [Matrix.sub_apply, Matrix.sub_apply, scalar_left, scalar_right, unit_middle, unit_middle]
  exact h.constant i j k l

variable [Algebra ℂ A] {b : ℂ}

lemma recover_right (h : RTT S C) (hu : IsUnit S) (he : S * Y = C + b • 1) :
    Brackets S Y := by
  rw [covariance]
  intro i j
  apply hu.mul_left_cancel
  have hs := (covariance.mp h.linear i j).eq
  have hc := (covariance.mp h.mixed i j).eq
  rw [← Matrix.mul_assoc, ← hs, Matrix.mul_assoc, he, ← Matrix.mul_assoc S, he,
    Matrix.mul_add, Matrix.add_mul, hc, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one]

lemma recover_left (h : RTT (X+Y) (X*Y)) (hu : IsUnit (X+Y)) (hy : Y*Y = b • 1) :
    Brackets (X+Y) X := by
  have he : (X+Y) * Y = X*Y + b • 1 := by rw [Matrix.add_mul, hy]
  have hr := h.recover_right hu he
  rw [covariance]
  intro i j
  have hc := (covariance.mp h.linear i j).sub_right (covariance.mp hr i j)
  rwa [add_sub_cancel_right] at hc

end RTT

end Kpz.Profile.Scatter
