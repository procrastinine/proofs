module

public import Kpz.Profile.WaveSchurBlock

/-!
# Exact projection identities at a boundary of the rectangle

Conjugating a projection by the product around a path gives a matrix
of operators. An inside factor preserves its range, and an outside
factor preserves the complementary range. Comparing two paths differing
by one incoming interval then gives an exact difference formula.
-/

@[expose] public section

noncomputable section

namespace Kpz.Profile.UniformColour.Certificate.Square.Cauchy

variable {R : Type*} [Ring R] {p : R} {W V X : Rˣ}

/-- A multiplier preserving the image of p. -/
def Inside (p g : R) := (1-p)*g*p = 0

/-- A multiplier preserving the image of 1−p. -/
def Outside (p g : R) := p*g*(1-p) = 0

def projection (p : R) (W : Rˣ) := ↑W⁻¹ * p * (W:R)

lemma complement (p : R) (W : Rˣ) : 1-projection p W = projection (1-p) W := by
  rw [projection,projection,mul_sub,mul_one,sub_mul,Units.inv_mul]

lemma idempotent (hp : p*p = p) (W : Rˣ) :
    projection p W * projection p W = projection p W := by
  unfold projection
  simp only [mul_assoc,Units.mul_inv_cancel_left]
  rw [← mul_assoc p,hp]

lemma push (p : R) (W X : Rˣ) :
    projection p (W*X⁻¹) = ↑X * projection p W * ↑X⁻¹ := by
  simp only [projection,mul_inv_rev,inv_inv,Units.val_mul,mul_assoc]

lemma compress (p : R) (W V : Rˣ) (a : R) :
    projection p W * a * projection (1-p) V =
      ↑W⁻¹ * (p * (↑W * a * ↑V⁻¹) * (1-p)) * (V:R) := by
  simp only [projection,mul_assoc]

lemma inside (h : Inside p (↑W * ↑V⁻¹)) :
    (1-projection p W)*projection p V = 0 := by
  have hh := compress (1-p) W V 1
  rw [mul_one,sub_sub_cancel,mul_one,h,mul_zero,zero_mul] at hh
  rwa [complement]

lemma outside (h : Outside p (↑W * ↑V⁻¹)) :
    projection p W*(1-projection p V) = 0 := by
  have hh := compress p W V 1
  rw [mul_one,mul_one,h,mul_zero,zero_mul] at hh
  rwa [complement]

lemma bottom {T : R} (hi : Inside p (↑W * ↑V⁻¹)) (ho : Outside p (↑W * T * ↑V⁻¹)) :
    projection p W - projection p V =
      projection p W * (1-T) * (1-projection p V) := by
  have h₁ := inside hi
  have h₂ := compress p W V T
  rw [ho,mul_zero,zero_mul,← complement] at h₂
  rw [mul_sub (projection p W),mul_one,sub_mul,h₂,sub_zero,mul_sub,mul_one]
  rw [sub_mul,one_mul,sub_eq_zero] at h₁
  rw [← h₁]

lemma side {T : R} (ho : Outside p (↑W * ↑V⁻¹)) (hi : Inside p (↑W * T * ↑V⁻¹)) :
    projection p W - projection p V =
      -((1-projection p W) * (1-T) * projection p V) := by
  have h₁ := outside ho
  have h₂ := compress (1-p) W V T
  rw [sub_sub_cancel,hi,mul_zero,zero_mul,← complement] at h₂
  rw [mul_sub,mul_one,sub_mul,h₂,sub_zero,sub_mul,one_mul,neg_sub]
  rw [mul_sub,mul_one,sub_eq_zero] at h₁
  rw [← h₁]

lemma Inside.mul {g k : R} (h : Inside p g) (h' : Inside p k) : Inside p (g*k) := by
  have he : p*k*p = k*p := by
    rw [Inside,sub_mul,one_mul,sub_mul,sub_eq_zero] at h'
    exact h'.symm
  rw [Inside,mul_assoc,mul_assoc,← he,← mul_assoc,← mul_assoc,← mul_assoc,h,zero_mul,zero_mul]

lemma Outside.mul {g k : R} (h : Outside p g) (h' : Outside p k) : Outside p (g*k) := by
  have he : p*g*p = p*g := by
    rw [Outside,mul_sub,mul_one,sub_eq_zero] at h
    exact h.symm
  rw [Outside,← mul_assoc,← he,mul_assoc (p*g),mul_assoc,h',mul_zero]

end Kpz.Profile.UniformColour.Certificate.Square.Cauchy
