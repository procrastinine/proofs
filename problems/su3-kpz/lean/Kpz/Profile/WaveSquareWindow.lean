module

public import Kpz.Profile.WaveSquareTurn

/-!
# A plane cut out by two flags

Inside a past frame P, project away the columns of the excluded future
frame Y. If the projection of Y has full rank, the remaining subspace has
the difference of the two dimensions. The formulas below also specify its
covariance under rotations preserving the past plane.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped ComplexOrder

namespace Kpz.Profile.UniformColour.Certificate.Square.Rotation

variable {d n p k : ℕ}
  {P : Matrix (Fin d) (Fin n) ℂ} {Y : Matrix (Fin d) (Fin p) ℂ}
  {X : Matrix (Fin d) (Fin k) ℂ}

def window (P : Matrix (Fin d) (Fin n) ℂ) (Y : Matrix (Fin d) (Fin p) ℂ) :=
  P * (1 - Angular.colSpace (Pᴴ * Y)) * Pᴴ

lemma plane_self (hp : Pᴴ * P = 1) : plane P * P = P := by
  rw [plane,Matrix.mul_assoc,hp,Matrix.mul_one]

lemma plane_star (P : Matrix (Fin d) (Fin n) ℂ) : (plane P)ᴴ = plane P := by
  rw [plane,conjTranspose_mul,conjTranspose_conjTranspose]

lemma window_eq (P : Matrix (Fin d) (Fin n) ℂ) (Y : Matrix (Fin d) (Fin p) ℂ) :
    window P Y =
      plane P - plane P * Y * (Yᴴ * (plane P * Y))⁻¹ * Yᴴ * plane P := by
  rw [window,Angular.colSpace,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,
    conjTranspose_mul,conjTranspose_conjTranspose,plane]
  simp only [Matrix.mul_assoc]

lemma window_fixed (hp : plane P * X = X) (hy : Yᴴ * X = 0) :
    window P Y * X = X := by
  rw [window_eq,Matrix.sub_mul,Matrix.mul_assoc _ (plane P) X,hp,Matrix.mul_assoc _ Yᴴ X,hy,
    Matrix.mul_zero,sub_zero]

structure Inside (P : Matrix (Fin d) (Fin n) ℂ) (Y : Matrix (Fin d) (Fin p) ℂ)
    (X : Matrix (Fin d) (Fin k) ℂ) : Prop where
  unit : Xᴴ * X = 1
  past : plane P * X = X
  future : Yᴴ * X = 0
  image : window P Y = plane X

theorem inside (hp : Pᴴ * P = 1) (ha : ((Pᴴ*Y)ᴴ * (Pᴴ*Y)).PosDef) (hs : p ≤ n) :
    ∃ X : Matrix (Fin d) (Fin (n-p)) ℂ, Inside P Y X := by
  obtain ⟨U,hu,ho⟩ := complement (Pᴴ*Y) ha (show p+(n-p)=n by omega)
  refine ⟨P*U,product hp hu,?_,?_,?_⟩
  · rw [← Matrix.mul_assoc,plane_self hp]
  · rw [← conjTranspose_eq_zero,conjTranspose_mul,conjTranspose_mul,
      conjTranspose_conjTranspose,Matrix.mul_assoc,ho]
  have he := Angular.complementary_columns ha hu ho (by omega)
  rw [window,show 1 - Angular.colSpace (Pᴴ * Y) = U*Uᴴ by
    exact sub_eq_iff_eq_add.mpr ((add_comm _ _).trans he).symm,
    plane,conjTranspose_mul]
  simp only [Matrix.mul_assoc]

lemma window_turn {U : Group d} (h : U.val * plane P = plane P * U.val)
    (Y : Matrix (Fin d) (Fin p) ℂ) :
    window P (U.val * Y) = U.val * window P Y * U.valᴴ := by
  have hc : plane P * (U.val * Y) = U.val * (plane P * Y) := by
    rw [← Matrix.mul_assoc,← h,Matrix.mul_assoc]
  have hh : U.valᴴ * plane P = plane P * U.valᴴ := by
    have he := congrArg Matrix.conjTranspose h
    rw [conjTranspose_mul,conjTranspose_mul,plane_star] at he
    exact he.symm
  rw [window_eq,window_eq,hc,conjTranspose_mul,Matrix.mul_assoc Yᴴ U.valᴴ,
    ← Matrix.mul_assoc U.valᴴ U.val,unit,Matrix.one_mul,
    Matrix.mul_sub,Matrix.sub_mul,h,Matrix.mul_assoc (plane P) U.val U.valᴴ,
    show U.val * U.valᴴ = 1 from U.property.2,Matrix.mul_one]
  simp only [Matrix.mul_assoc,hh]

lemma rotateIn_preserves (hp : plane P * X = X) (hx : Xᴴ*X=1) (L : Group k) :
    (rotateIn hx L).val * plane P = plane P * (rotateIn hx L).val := by
  have h := congrArg Matrix.conjTranspose hp
  rw [conjTranspose_mul,plane_star] at h
  rw [rotateIn_eq,Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,
    Matrix.mul_assoc _ Xᴴ (plane P),h,← Matrix.mul_assoc (plane P) _ Xᴴ,
    ← Matrix.mul_assoc (plane P) X,hp]

end Kpz.Profile.UniformColour.Certificate.Square.Rotation
