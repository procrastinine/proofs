import Kpz.Profile.ScatterRTTCovariance

/-!
# The possible defect of independent evaluation factors

Suppose that a quadratic RTT matrix has been factored into two
linear matrices. Covariance alone does not yet say that entries in
different factors commute. The constant RTT relation constrains
their commutators by an identity with the site swap.
-/

noncomputable section

open Matrix

namespace Kpz.Profile.Scatter

variable {A : Type} [Ring A] [Algebra ℂ A] {b : ℂ}

namespace Recovery

lemma commutator_cancel {S C X Y M E : A} (hu : IsUnit S)
    (hs : S = X + Y) (he : S * Y = C + b • 1) (hc : C * Y = b • X)
    (h₁ : M * S - S * M = C * E - E * C)
    (h₂ : M * C - C * M = C * E * S - S * E * C) :
    M * Y - Y * M = Y * E * X - E * C := by
  apply hu.mul_left_cancel
  calc
    S * (M*Y - Y*M) = M*C - C*M - (M*S - S*M)*Y := by
      rw [mul_sub, sub_mul, mul_assoc M, mul_assoc S, ← mul_assoc S Y M, he,
        mul_add, add_mul, mul_smul_comm, smul_mul_assoc, one_mul, mul_one]
      abel
    _ = C*E*X - S*E*C + E*(C*Y) := by
      rw [h₁, h₂, sub_mul, mul_assoc E C, hs, mul_add (C * E)]
      abel
    _ = S * (Y*E*X - E*C) := by
      rw [hc, mul_sub S, ← mul_assoc S (Y*E), ← mul_assoc S Y, he, add_mul, add_mul,
        smul_mul_assoc, one_mul, smul_mul_assoc, mul_smul_comm, ← mul_assoc S E]
      abel

lemma defect_commutator {X Y N E : A} (hy : Y * Y = b • 1)
    (hn : (X+Y) * N - N * (X+Y) = E * Y - Y * E) :
    (X*Y*N - N*(X*Y)) + (X+Y) * (X*N - N*X) = X*E*Y - X*Y*E := by
  calc
    _ = (X+Y) * ((X+Y)*N - N*(X+Y)) + ((X+Y)*N - N*(X+Y)) * Y := by
      simp only [add_mul, mul_add, mul_sub, sub_mul, mul_assoc]
      have hc : Y * (Y * N) = N * (Y * Y) := by
        rw [← mul_assoc, hy, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
      rw [hc]
      abel
    _ = _ := by
      rw [hn]
      simp only [add_mul, mul_sub, sub_mul, mul_assoc]
      have hc : Y * (Y * E) = E * (Y * Y) := by
        rw [← mul_assoc, hy, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
      rw [hc]
      abel

end Recovery

variable {d : Type} [Fintype d] [DecidableEq d] {S C X Y : Matrix d d A}

def interaction (X Y : Matrix d d A) (k l : d) :=
  X * scalar d (Y k l) - scalar d (Y k l) * X

omit [Algebra ℂ A] in
lemma interaction_apply (X Y : Matrix d d A) (i j k l : d) :
    interaction X Y k l i j = X i j * Y k l - Y k l * X i j := by
  rw [interaction, Matrix.sub_apply, Recovery.scalar_right, Recovery.scalar_left]

namespace RTT

open Recovery

lemma constant_right (h : RTT (X+Y) (X*Y)) (hu : IsUnit (X+Y))
    (hy : Y*Y = b • 1) (i j k l : d) :
    (X*Y) i j * Y k l - Y k l * (X*Y) i j =
      Y k j * X i l - (if k = j then (X*Y) i l else 0) := by
  have h₁ : (X+Y) * Y = X*Y + b • 1 := by rw [Matrix.add_mul, hy]
  have h₂ : X*Y*Y = b • X := by rw [Matrix.mul_assoc, hy, Matrix.mul_smul, Matrix.mul_one]
  have he := commutator_cancel hu rfl h₁ h₂ (h.mixed_matrix i j) (h.constant_matrix i j)
  have hp := congrArg (fun Z : Matrix d d A => Z k l) he
  simpa only [Matrix.sub_apply, scalar_left, scalar_right, unit_middle, unit_left] using hp

lemma interaction_swap (h : RTT (X+Y) (X*Y)) (hu : IsUnit (X+Y))
    (hy : Y*Y = b • 1) (i j k l : d) :
    ((X+Y) * interaction X Y k l) i j = interaction X Y k j i l := by
  have h₁ : (X+Y) * Y = X*Y + b • 1 := by rw [Matrix.add_mul, hy]
  have hr := h.recover_right hu h₁
  have hn : (X+Y) * scalar d (Y k l) - scalar d (Y k l) * (X+Y) =
      single l k (1 : A) * Y - Y * single l k (1 : A) := by
    ext i j
    rw [Matrix.sub_apply, Matrix.sub_apply, scalar_left, scalar_right, unit_left, unit_right]
    exact hr i j k l
  have hp := congrArg (fun Z : Matrix d d A => Z i j) (defect_commutator hy hn)
  rw [Matrix.add_apply, Matrix.sub_apply, scalar_left, scalar_right,
    h.constant_right hu hy, Matrix.sub_apply, unit_middle, unit_right] at hp
  rw [interaction_apply]
  rw [interaction]
  exact (eq_sub_of_add_eq' hp).trans (by abel)

lemma interaction_antisymm (h : RTT (X+Y) (X*Y)) (hu : IsUnit (X+Y))
    (hy : Y*Y = b • 1) (i j k l : d) :
    interaction X Y k l i j = -interaction X Y i j k l := by
  have h₁ : (X+Y) * Y = X*Y + b • 1 := by rw [Matrix.add_mul, hy]
  have hr := h.recover_right hu h₁
  have h₂ := hr i j k l
  have h₃ := hr k l i j
  simp only [Matrix.add_apply, add_mul, mul_add] at h₂ h₃
  rw [interaction_apply, interaction_apply]
  apply eq_neg_of_add_eq_zero_left
  calc
    _ = _ := (by abel : _ = _) |>.trans (congrArg₂ (· + ·) h₂ h₃)
    _ = 0 := by abel

end RTT

end Kpz.Profile.Scatter
