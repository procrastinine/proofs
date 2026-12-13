module

public import Quench.Potts.MeanZero
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# A unitary cell on the boundary of the inversion strip

At one edge of the strip the two weights determine a different orthogonal
basis of the same mean-zero space for each physical colour. This fact will
control products of arbitrary length.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Inversion

open Matrix

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
variable {u r : ℂ}

local notation "Q" => (Fintype.card C : ℂ)

omit [DecidableEq C] in
theorem card_ne : Q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero

omit [Nonempty C] [DecidableEq C] in
theorem card_star : star Q = Q := by simp

omit [Nonempty C] in
@[simp] theorem mean_star (a b : C) : star (meanZero a b : ℂ) = meanZero a b := by
  simp [meanZero, apply_ite star]

/-- Column at fixed first colour. -/
def vec (u r : ℂ) (a b j : C) := u * meanZero a j + r * meanZero b j

omit [Nonempty C] in
theorem overlap (a b c : C) :
    ∑ j, star (vec u r a b j) * vec u r a c j =
    star u * u * meanZero a a + star u * r * meanZero a c +
      star r * u * meanZero b a + star r * r * meanZero b c := by
  have rearr (j : C) : star (vec u r a b j) * vec u r a c j =
      star u * u * (meanZero a j * meanZero a j) +
      star u * r * (meanZero a j * meanZero c j) +
      star r * u * (meanZero b j * meanZero a j) +
      star r * r * (meanZero b j * meanZero c j) := by
    simp only [vec, star_add, star_mul, mean_star]
    ring
  simp only [rearr, sum_add_distrib, ← mul_sum, sum_meanZero_mul]


/-- The two scalar equalities on the right edge of the strip. -/
structure Boundary (C : Type*) [Fintype C] (u r : ℂ) : Prop where
  radius : (Fintype.card C : ℂ) * (star r * r) = 1
  balance : (Fintype.card C : ℂ) * (star u * u) = star (u+r) * (u+r)

theorem Boundary.orthogonal (h : Boundary C u r) (a b c : C) (hab : a ≠ b) (hac : a ≠ c) :
    Q * ∑ j, star (vec u r a b j) * vec u r a c j = if b = c then 1 else 0 := by
  have k := h.balance
  rw [star_add] at k
  rw [overlap]
  simp only [meanZero, ite_true, ite_eq_right hac, ite_eq_right hab.symm]
  have hn := card_ne (C := C)
  by_cases hbc : b = c
  · simp only [ite_eq_left hbc]
    field_simp
    linear_combination k + h.radius
  · simp only [ite_eq_right hbc]
    field_simp
    linear_combination k

omit [Nonempty C] in
theorem frame_sum (u r : ℂ) (b j k : C) :
    ∑ a, star (vec u r b a j) * vec u r b a k =
      Q * (star u * u) * (meanZero b j * meanZero b k) + star r * r * meanZero j k := by
  have rearr (a : C) : star (vec u r b a j) * vec u r b a k =
      star u * u * (meanZero b j * meanZero b k) +
      (star u * r * meanZero b j) * meanZero k a +
      (star r * u * meanZero b k) * meanZero j a +
      star r * r * (meanZero j a * meanZero k a) := by
    simp only [vec, star_add, star_mul, mean_star, meanZero_symm a j, meanZero_symm a k]
    ring
  simp only [rearr, sum_add_distrib, ← mul_sum, sum_meanZero, sum_meanZero_mul,
    sum_const, card_univ, nsmul_eq_mul]
  ring

omit [Nonempty C] in
theorem Boundary.frame (h : Boundary C u r) (b j k : C) :
    Q * ∑ a, (if a = b then 0 else star (vec u r b a j) * vec u r b a k) =
    meanZero j k := by
  let f (a : C) := star (vec u r b a j) * vec u r b a k
  have diag : f b = Q * (star u * u) * (meanZero b j * meanZero b k) := by
    rw [h.balance]
    simp only [f, vec, star_add, star_mul, mean_star]
    ring
  have hs : ∑ a, (if a = b then 0 else f a) = (∑ a, f a) - f b := by
    have h₀ : (∑ a, if a = b then f a else 0) = f b := by simp
    rw [← h₀, ← sum_sub_distrib]
    exact sum_congr rfl fun a _ => by split <;> simp
  rw [hs, diag, show ∑ a, f a = _ from frame_sum u r b j k, add_sub_cancel_left,
    ← mul_assoc, h.radius, one_mul]

/-- View all the projected blocks as a single operator on two colours. -/
def cell (C : Type*) [Fintype C] [DecidableEq C] (u r : ℂ) : Matrix (C × C) (C × C) ℂ :=
  Matrix.of fun a b => projected u r a.1 b.1 a.2 b.2

omit [Nonempty C] in
theorem projected_eq {a b : C} (hab : a ≠ b) (j k : C) :
    projected u r a b j k = Q * vec u r a b j * vec u r b a k := by
  simp only [projected, ite_eq_right hab, of_apply, vec]
  ring

omit [Nonempty C] in
@[simp] theorem projected_self (a : C) : projected u r a a = 0 := by simp [projected]

theorem Boundary.column (h : Boundary C u r) (a b c j k : C) :
    ∑ i, star (projected u r a b i j) * projected u r a c i k =
      if b = c then Q * (if a = b then 0 else star (vec u r b a j) * vec u r b a k)
      else 0 := by
  by_cases hab : a = b
  · simp [hab]
  by_cases hac : a = c
  · subst c
    simp [Ne.symm hab]
  have rearr (i : C) : star (projected u r a b i j) * projected u r a c i k =
      Q * (star (vec u r b a j) * vec u r c a k) *
       (Q * (star (vec u r a b i) * vec u r a c i)) := by
    rw [projected_eq hab, projected_eq hac, star_mul, star_mul, card_star]
    ring
  simp only [rearr, ← mul_sum, h.orthogonal a b c hab hac]
  by_cases hbc : b = c
  · subst c
    simp [hab]
  · simp [hbc]

/-- Constants are the only lost direction at each incoming colour. -/
theorem Boundary.unitary (h : Boundary C u r) :
    (cell C u r)ᴴ * cell C u r =
      Matrix.of fun b c => if b.1 = c.1 then (meanZero b.2 c.2 : ℂ) else 0 := by
  ext ⟨b,j⟩ ⟨c,k⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, cell, of_apply, h.column]
  by_cases hbc : b = c
  · subst c
    simpa [mul_sum, mul_ite] using h.frame b j k
  · simp [hbc]

open scoped Matrix.Norms.L2Operator

theorem partial_isometry {D : Type*} [Fintype D] [DecidableEq D] (A : Matrix D D ℂ)
    (h : Aᴴ * A * (Aᴴ * A) = Aᴴ * A) : ‖A‖ ≤ 1 := by
  have hp := l2_opNorm_conjTranspose_mul_self (Aᴴ * A)
  rw [conjTranspose_mul, conjTranspose_conjTranspose, h,
    l2_opNorm_conjTranspose_mul_self] at hp
  have h1 : ‖A‖ * ‖A‖ ≤ 1 := by nlinarith
  nlinarith

omit [Nonempty C] in
theorem block_norm {D : Type*} [Fintype D] [DecidableEq D]
    (B : Matrix (D × C) (D × C) ℂ)
    (h : Bᴴ * B = Matrix.of fun b c => if b.1 = c.1 then (meanZero b.2 c.2 : ℂ) else 0) :
    ‖B‖ ≤ 1 := by
  apply partial_isometry
  rw [h]
  ext ⟨b,j⟩ ⟨c,k⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, of_apply]
  have hx (j k : C) : ∑ i, (meanZero j i : ℂ) * meanZero i k = meanZero j k := by
    conv_lhs =>
      arg 2
      ext i
      rw [meanZero_symm i k]
    exact sum_meanZero_mul _ _
  by_cases hbc : b = c
  · subst c
    simp [ite_mul, mul_ite, hx, eq_comm]
  · simp [ite_mul, mul_ite, hbc]
theorem Boundary.norm (h : Boundary C u r) : ‖cell C u r‖ ≤ 1 :=
  block_norm _ h.unitary

end Quench.Potts.Inversion
end
