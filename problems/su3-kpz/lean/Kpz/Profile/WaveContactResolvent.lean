import Kpz.Profile.CoherentFrame

/-!
# Hilbert–Schmidt control from an unshifted inverse

In a real-rapidity exchange the shift of the total spin is purely
imaginary. Multiplying by the unshifted inverse therefore increases
the squared norm by a nonnegative term. The inverse moment at zero
suffices for all rapidities.
-/

noncomputable section

open Matrix Kpz.CurrentBound Kpz.Lax Kpz.Rows.Gate
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Profile.Cut.Contact

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {A B T X : Matrix ι ι ℂ} {s t δ : ℝ}


lemma right_scaled (hA : A * Aᴴ = ((s:ℂ)^2) • 1) (hs : 0 ≤ s) (X : Matrix ι ι ℂ) :
    hn (X * A) = s * hn X := by
  have hh := hn_nonneg X
  apply (sq_eq_sq₀ (hn_nonneg _) (by positivity)).mp
  rw [mul_pow,hn_sq,hn_sq,conjTranspose_mul,Matrix.mul_assoc,Matrix.trace_mul_comm,
    Matrix.mul_assoc,Matrix.mul_assoc,hA,Matrix.mul_smul,Matrix.mul_one,Matrix.mul_smul,
    Matrix.trace_smul,smul_eq_mul,← Complex.ofReal_pow,Complex.re_ofReal_mul]

lemma skew_increase (h : Tᴴ = T) (X : Matrix ι ι ℂ) (δ : ℝ) :
    hn X ≤ hn (X + (Complex.I * (δ:ℂ)) • (T*X)) := by
  let Y := (Complex.I * (δ:ℂ)) • (T*X)
  have he : Xᴴ * Y + Yᴴ * X = 0 := by
    unfold Y
    rw [conjTranspose_smul,conjTranspose_mul,h,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_assoc,Complex.star_def,map_mul,Complex.conj_I,Complex.conj_ofReal,
      neg_mul,neg_smul,add_neg_cancel]
  have hh : (X+Y)ᴴ*(X+Y) = Xᴴ*X + Yᴴ*Y := by
    rw [conjTranspose_add,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,
      ← add_assoc,add_assoc (Xᴴ * X),he,add_zero]
  apply (sq_le_sq₀ (hn_nonneg _) (hn_nonneg _)).mp
  rw [hn_sq,hn_sq,hh,trace_add,Complex.add_re,← hn_sq Y]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma inverse_adjoint (h : Tᴴ = T) : (Ring.inverse T)ᴴ = Ring.inverse T := by
  rw [← Matrix.star_eq_conjTranspose,← Ring.inverse_star,Matrix.star_eq_conjTranspose,h]

lemma skew_inverse (h : Tᴴ = T) (hu : IsUnit T) (X : Matrix ι ι ℂ) (δ : ℝ) :
    hn X ≤ hn (Ring.inverse T * (T * X + (Complex.I * (δ:ℂ)) • X)) := by
  rw [Matrix.mul_add,← Matrix.mul_assoc,Ring.inverse_mul_cancel _ hu,Matrix.one_mul,
    Matrix.mul_smul]
  exact skew_increase (inverse_adjoint h) X δ

lemma inverse_difference (hA : A * Aᴴ = ((s:ℂ)^2) • 1) (hB : B * Bᴴ = ((t:ℂ)^2) • 1)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s ≤ t)
    (h : (A+B)ᴴ = A+B) (hu : IsUnit (A+B))
    (he : (A+B)*X + (Complex.I*(δ:ℂ)) • X =
      (((s:ℂ)^2-(t:ℂ)^2)) • 1 + (Complex.I*(δ:ℂ)) • (A-B)) :
    normalizedHS X ≤ (s+t)*(t-s+|δ|)*normalizedHS (Ring.inverse (A+B)) := by
  let R := Ring.inverse (A+B)
  have hN : hn (R*(A-B)) ≤ (s+t)*hn R := by
    rw [Matrix.mul_sub,sub_eq_add_neg,add_mul,← right_scaled hA hs,← right_scaled hB ht]
    exact (hn_add_le _ _).trans_eq (by rw [hn_neg])
  have hp : ‖(s:ℂ)^2 - (t:ℂ)^2‖ = (s+t)*(t-s) := by
    rw [← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by nlinarith)]
    ring
  have hx := skew_inverse h hu X δ
  rw [he,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,Matrix.mul_smul] at hx
  unfold normalizedHS
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  refine (hx.trans (hn_add_le _ _)).trans ?_
  rw [hn_smul,hn_smul,hp,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hN (abs_nonneg _))).trans_eq (by
    unfold R; ring)

end Kpz.Profile.Cut.Contact
