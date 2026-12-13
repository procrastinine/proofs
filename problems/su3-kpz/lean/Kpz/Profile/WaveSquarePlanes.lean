module

public import Kpz.Profile.WaveSquareDual
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Overlap norms without a choice of basis

The largest overlap is the norm of a product of orthogonal projections.
For the inverse, extend the compressed Gram operator by the identity on
the other summand before inverting. The determinant of this extension is
the original Gram determinant, so the same formula holds with the value
zero on singular overlaps.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Square.Rotation

variable {n p d : ℕ} {E : Matrix (Fin d) (Fin n) ℂ} {M : Matrix (Fin d) (Fin p) ℂ}

def plane (M : Matrix (Fin d) (Fin p) ℂ) := M * Mᴴ

def extend (P Q : Angular.SquareMatrix d) := 1 + Q * (P - 1) * Q

def inverseOn (P Q : Angular.SquareMatrix d) := P * Q * (extend P Q)⁻¹

lemma frame_norm_left (he : Eᴴ * E = 1) (A : Matrix (Fin n) (Fin p) ℂ) :
    ‖E * A‖ = ‖A‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),sq,sq,
    ← l2_opNorm_conjTranspose_mul_self,← l2_opNorm_conjTranspose_mul_self,
    conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Eᴴ E,he,Matrix.one_mul]

lemma frame_norm (he : Eᴴ * E = 1) (hm : Mᴴ * M = 1)
    (A : Matrix (Fin n) (Fin p) ℂ) : ‖E * A * Mᴴ‖ = ‖A‖ := by
  rw [← l2_opNorm_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose,
    frame_norm_left hm,l2_opNorm_conjTranspose,frame_norm_left he]

lemma overlap_norm (he : Eᴴ * E = 1) (hm : Mᴴ * M = 1) :
    ‖plane E * plane M‖ = ‖Eᴴ * M‖ := by
  rw [plane,plane,← Matrix.mul_assoc,Matrix.mul_assoc E Eᴴ,frame_norm he hm]

private lemma push (hm : Mᴴ * M = 1) (G : Angular.SquareMatrix p) :
    Mᴴ * (1 + M * (G - 1) * Mᴴ)⁻¹ = G⁻¹ * Mᴴ := by
  let H := 1 + M * (G - 1) * Mᴴ
  have hd : H.det = G.det := by
    unfold H
    rw [det_one_add_mul_comm,← Matrix.mul_assoc,hm,Matrix.one_mul,add_sub_cancel]
  by_cases hg : IsUnit G.det
  · have hh : IsUnit H.det := hd.symm ▸ hg
    have he : Mᴴ * H = G * Mᴴ := by
      unfold H
      rw [Matrix.mul_add,Matrix.mul_one,← Matrix.mul_assoc,← Matrix.mul_assoc,hm,
        Matrix.one_mul,Matrix.sub_mul,Matrix.one_mul,add_sub_cancel]
    have hi := congrArg (fun A => G⁻¹ * A * H⁻¹) he
    rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv_cancel_right _ _ hh,
      ← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hg,Matrix.one_mul] at hi
    exact hi.symm
  have hh : ¬IsUnit H.det := by rwa [hd]
  change Mᴴ * H⁻¹ = _
  rw [nonsing_inv_apply_not_isUnit _ hh,nonsing_inv_apply_not_isUnit _ hg,
    Matrix.zero_mul,Matrix.mul_zero]

lemma inverse_formula (hm : Mᴴ * M = 1) :
    inverseOn (plane E) (plane M) = E * dual (Eᴴ * M) * Mᴴ := by
  have he : extend (plane E) (plane M) =
      1 + M * ((Eᴴ*M)ᴴ * (Eᴴ*M) - 1) * Mᴴ := by
    have hf : Mᴴ * ((E * Eᴴ) - 1) * M = (Eᴴ*M)ᴴ * (Eᴴ*M) - 1 := by
      rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,hm,conjTranspose_mul,
        conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    rw [extend,plane,plane,← hf]
    simp only [Matrix.mul_assoc]
  rw [inverseOn,he,plane,plane,← Matrix.mul_assoc (E*Eᴴ) M Mᴴ,
    Matrix.mul_assoc _ Mᴴ (_⁻¹),push hm,dual]
  simp only [Matrix.mul_assoc]

lemma inverse_norm (he : Eᴴ * E = 1) (hm : Mᴴ * M = 1) :
    ‖inverseOn (plane E) (plane M)‖ = ‖dual (Eᴴ * M)‖ := by
  rw [inverse_formula hm,frame_norm he hm]

end Kpz.Profile.UniformColour.Certificate.Square.Rotation
