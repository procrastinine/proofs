import Kpz.Profile.ScatterRational
import Kpz.Profile.ScatterDual

/-!
# A single rotating input contributes only degree two

Use the real Cayley coordinate `t` on the rotation circle. A projection
rotated by `(1+it)/(1-it)` on the range of `E` has polynomial entries
after multiplication by `1+t²`. Since a label appears just once, the
same common denominator works for the full product and its dual,
regardless of the length of the list.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix
open scoped ComplexConjugate

namespace Kpz.Profile.Scatter

variable {α d : Type} [Fintype d] [DecidableEq d] [Nonempty d]

/-- The denominator of the unitary in the Cayley coordinate. -/
def phaseDen (t : ℝ) : ℂ := 1 - Complex.I * t

/-- Common denominator of the rotating projection. -/
def scale (t : ℝ) : ℂ := phaseDen t * conj (phaseDen t)

lemma phaseDen_ne (t : ℝ) : phaseDen t ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp [phaseDen] at this

lemma scale_ne (t : ℝ) : scale t ≠ 0 :=
  mul_ne_zero (phaseDen_ne t) (by simpa using phaseDen_ne t)

lemma scale_star (t : ℝ) : star (scale t) = scale t := by
  simp [scale, mul_comm]

lemma phaseDen_degree : PolyBound 1 phaseDen :=
  (PolyBound.const 1).sub (PolyBound.parameter.const_mul Complex.I)

lemma scale_degree : PolyBound 2 scale := phaseDen_degree.mul phaseDen_degree.conjugate

/-- Numerator of the unitary rotating the range of `E`. -/
def rotationNum (E : Plane d) (t : ℝ) : Matrix d d ℂ :=
  phaseDen t • (1 : Matrix d d ℂ) + (2 * Complex.I * (t : ℂ)) • E.val

def rotation (E : Plane d) (t : ℝ) : Matrix d d ℂ :=
  (phaseDen t)⁻¹ • rotationNum E t

lemma rotationNum_degree (E : Plane d) : MatrixBound 1 (rotationNum E) :=
  (MatrixBound.smul_const phaseDen_degree _).add
    (MatrixBound.smul_const (PolyBound.parameter.const_mul (2 * Complex.I)) _)

lemma rotationNum_unitary (E : Plane d) (t : ℝ) :
    (rotationNum E t)ᴴ * rotationNum E t = scale t • (1 : Matrix d d ℂ) := by
  have he : E.valᴴ = E.val := E.property.isSelfAdjoint
  simp only [rotationNum, scale, phaseDen, conjTranspose_add, conjTranspose_smul,
    conjTranspose_one, he, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, E.property.isIdempotentElem.eq, Complex.star_def,
    map_sub, map_one, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  module

lemma rotation_unitary (E : Plane d) (t : ℝ) :
    (rotation E t)ᴴ * rotation E t = 1 := by
  rw [rotation, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, rotationNum_unitary,
    smul_smul, smul_smul, Complex.star_def, map_inv₀, ← _root_.mul_inv_rev]
  change ((scale t)⁻¹ * scale t) • (1 : Matrix d d ℂ) = 1
  rw [inv_mul_cancel₀ (scale_ne t), one_smul]

/-- Rotation of one plane, with all other plane labels fixed. -/
def vary [DecidableEq α] (P : α → Plane d) (i : α) (E : Plane d) (t : ℝ) : α → Plane d :=
  Function.update P i
    ⟨rotate (rotation E t) (P i).val, rotate_proj (rotation_unitary E t) (P i).property⟩

lemma rotation_degree (E : Plane d) (P : Matrix d d ℂ) :
    MatrixBound 2 (fun t => scale t • rotate (rotation E t) P) := by
  have he : (fun t => scale t • rotate (rotation E t) P) =
      fun t => rotationNum E t * P * (rotationNum E t)ᴴ := by
    funext t
    have h : phaseDen t • rotation E t = rotationNum E t := by
      rw [rotation, smul_smul, mul_inv_cancel₀ (phaseDen_ne t), one_smul]
    conv_rhs => rw [← h]
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Complex.star_def, scale, rotate]
  rw [he]
  exact ((rotationNum_degree E).mul (MatrixBound.const (n := 0) P)).mul (rotationNum_degree E).adjoint

lemma rotated_factor_degree (E : Plane d) (a : RowLabel) (P : Matrix d d ℂ) (z : ℂ) :
    MatrixBound 2 (fun t => scale t • a.factor (rotate (rotation E t) P) z) := by
  simp only [RowLabel.factor, smul_add, smul_comm (scale _) (a.upper - a.lower)]
  exact (MatrixBound.smul_const scale_degree _).add
    ((rotation_degree E P).const_smul _)

variable [DecidableEq α] (s : α → RowLabel) {I : List α} (P : α → Plane d) (i : α) (E : Plane d)

lemma product_vary_outside (hi : i ∉ I) (z : ℂ) (t : ℝ) :
    product s I (vary P i E t) z = product s I P z := by
  apply product_congr
  intro k hk
  exact Function.update_of_ne (show k ≠ i from fun h => hi (h ▸ hk)) _ _

theorem product_rotation_degree (hs : Separated s I) (z : ℂ) :
    MatrixBound 2 (fun t => scale t • product s I (vary P i E t) z) := by
  by_cases hi : i ∈ I
  · obtain ⟨A, B, rfl⟩ := List.append_of_mem hi
    obtain ⟨_, hb, hab⟩ := List.pairwise_append.mp hs
    have hiA : i ∉ A := fun h => hab i h i (by simp) rfl
    have hiB : i ∉ B := fun h => (List.pairwise_cons.mp hb).1 i h rfl
    have he (t : ℝ) : scale t • product s (A ++ i :: B) (vary P i E t) z =
        product s A P z * (scale t • (s i).factor (rotate (rotation E t) (P i).val) z *
          product s B P z) := by
      rw [product_append, product_cons, product_vary_outside s P i E hiA,
        product_vary_outside s P i E hiB, Matrix.smul_mul, Matrix.mul_smul, vary,
        Function.update_self]
    simp_rw [he]
    exact (MatrixBound.const (n := 0) _).mul
      ((rotated_factor_degree E (s i) (P i).val z).mul (MatrixBound.const (n := 0) _))
  · simp_rw [product_vary_outside s P i E hi]
    exact MatrixBound.smul_const scale_degree _

theorem dual_rotation_degree (hs : Separated s I) (z : ℂ) :
    MatrixBound 2 (fun t => scale t • dual s (vary P i E t) I z) := by
  have h := (product_rotation_degree s P i E hs (conj z)).adjoint
  simpa only [conjTranspose_smul, scale_star, dual] using h

end Kpz.Profile.Scatter
