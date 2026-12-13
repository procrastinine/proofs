module

public import Quench.Potts.Twist.Trace

/-!
# Polynomial seam rows and their reflected parameter

Keeping the two homogeneous coordinates independent includes the
endpoints where a ratio of coordinates would be singular. The
translation appearing in the transpose formula is the inverse of the
ket shift.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Twist

open Matrix

variable {J C K : Type*} [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]
  (D : Twist J C) [CommSemiring K]

def homogeneous (a d : K) : Matrix (J → C) (J → C) K :=
  Matrix.of fun b c => ∏ i, (a * (if c i = b i then 1 else 0) + d) *
    (a + (Fintype.card C : K) * d * (if D.advance c i = b i then 1 else 0))

def transfer (r : K) : Matrix (J → C) (J → C) K :=
  Matrix.of fun b c => ∏ i, ((if c i = b i then 1 else 0) + r) *
    (1 + (Fintype.card C : K) * r * (if D.advance c i = b i then 1 else 0))

/-- The ket shift over an arbitrary commutative semiring. -/
def shiftK (K : Type*) [CommSemiring K] : Matrix (J → C) (J → C) K :=
  closure D.advance (fun _ => 1)

omit [DecidableEq J] in
theorem plain_homogeneous (C : Type*) [Fintype C] [DecidableEq C] (s : Equiv.Perm J)
    (a d : K) : (plain C s).homogeneous a d = Potts.homogeneous C s a d := rfl

omit [DecidableEq J] in
theorem plain_transfer (C : Type*) [Fintype C] [DecidableEq C] (s : Equiv.Perm J)
    (r : K) : (plain C s).transfer r = Potts.transfer C s r := rfl

omit [DecidableEq J] in
theorem homogeneous_mul (a d e : K) :
    D.homogeneous (e * a) (e * d) = e ^ (2 * Fintype.card J) • D.homogeneous a d := by
  ext b c
  simp only [homogeneous, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [pow_mul, ← card_univ (α := J), ← prod_const, ← prod_mul_distrib]
  exact prod_congr rfl fun _ _ => by ring

omit [DecidableEq J] in
theorem homogeneous_one (r : K) : D.homogeneous 1 r = D.transfer r := by
  ext b c
  simp only [homogeneous, transfer, Matrix.of_apply, one_mul]

omit [DecidableEq J] in
theorem homogeneous_scale (a r : K) :
    D.homogeneous a (a * r) = a ^ (2 * Fintype.card J) • D.transfer r := by
  simpa only [mul_one, homogeneous_one] using D.homogeneous_mul 1 r a

omit [DecidableEq J] in
theorem transfer_ofReal (r : ℝ) : D.transfer (r : ℂ) = (D.T r).map Complex.ofReal := by
  ext b a
  simp [transfer, T, row, δ, q, Complex.ofReal_prod, apply_ite Complex.ofReal]

omit [Fintype C] [DecidableEq J] in
theorem shiftK_ofReal : D.shiftK ℂ = D.physical.map Complex.ofReal := by
  ext a b
  simp [shiftK, closure, physical, apply_ite Complex.ofReal]

theorem shiftK_inverse_mul (X : Matrix (J → C) (J → C) K) (b a : J → C) :
    ((D.shiftK K)ᵀ * X) b a = X (D.advance b) a := by
  simp [Matrix.mul_apply, shiftK, closure, ite_mul]

theorem shiftK_mul (X : Matrix (J → C) (J → C) K) (b a : J → C) :
    (D.shiftK K * X) b a = X (D.advance.symm b) a := by
  simp [Matrix.mul_apply, shiftK, closure, ← Equiv.eq_symm_apply, ite_mul]

theorem shiftK_inverse : D.shiftK K * (D.shiftK K)ᵀ = 1 := by
  ext b a
  rw [shiftK_mul, Matrix.one_apply]
  simp [shiftK, closure]

theorem inverse_shiftK : (D.shiftK K)ᵀ * D.shiftK K = 1 := by
  ext b a
  rw [shiftK_inverse_mul, Matrix.one_apply]
  simp [shiftK, closure, eq_comm]

omit [DecidableEq J] in
theorem simultaneous_poly (a d : K) (b c : J → C) :
    D.homogeneous a d (D.advance b) (D.advance c) = D.homogeneous a d b c := by
  simp only [homogeneous, Matrix.of_apply]
  conv_rhs => rw [← Equiv.prod_comp D.next]
  have he (x y : J → C) (i : J) : D.advance x i = D.advance y i ↔ x (D.next i) = y (D.next i) :=
    (D.link i).injective.eq_iff
  simp only [he]

theorem homogeneous_inverse (a d : K) :
    (D.shiftK K)ᵀ * D.homogeneous a d = D.homogeneous a d * (D.shiftK K)ᵀ := by
  ext b c
  rw [shiftK_inverse_mul]
  have he : (D.homogeneous a d * (D.shiftK K)ᵀ) b c =
      D.homogeneous a d b (D.advance.symm c) := by
    simp [Matrix.mul_apply, shiftK, closure, ← Equiv.eq_symm_apply, mul_ite]
  rw [he, ← D.simultaneous_poly a d b (D.advance.symm c), Equiv.apply_symm_apply]

section Field

variable {F : Type*} [Field F]

omit [DecidableEq J] in
theorem homogeneous_transpose (u a d : F)
    (h : u^2 = (Fintype.card C : F)) (hu : u ≠ 0) (b c : J → C) :
    (D.homogeneous a d)ᵀ b c = D.homogeneous (u*d) (a/u) (D.advance b) c := by
  have he (i : J) : D.advance c i = D.advance b i ↔ c (D.next i) = b (D.next i) := by
    simp [advance_apply]
  simp only [Matrix.transpose_apply, homogeneous, Matrix.of_apply, he, prod_mul_distrib, ← h]
  rw [Equiv.prod_comp D.next (fun i =>
    u*d + u^2 * (a/u) * (if c i = b i then 1 else 0))]
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  simp only [eq_comm]
  field_simp
  ring

theorem reflected (u a d : F) (h : u^2 = (Fintype.card C : F)) (hu : u ≠ 0) :
    (D.homogeneous a (d/u))ᵀ = (D.shiftK F)ᵀ * D.homogeneous d (a/u) := by
  ext b c
  rw [shiftK_inverse_mul, D.homogeneous_transpose u _ _ h hu, mul_div_cancel₀ _ hu]

end Field

end Quench.Potts.Twist
