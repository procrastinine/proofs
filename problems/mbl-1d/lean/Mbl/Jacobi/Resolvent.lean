module

public import Mbl.Jacobi.Estimates
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# Resolvent identities on a path

Write G for a symmetric matrix satisfying (z − T)G = εI over a commutative
real algebra. In the application ε is the nilpotent generator of the dual
numbers, with one copy of the equation for each simple eigenvalue.

The identities follow directly from the two neighboring equations. They
apply when any of the hopping coefficients vanish. Two different ways of
distributing the endpoints between the factors in a product give coupled
recurrences and avoid division by the hopping amplitudes.
-/

@[expose] public section
noncomputable section

namespace Mbl.Jacobi

/-- Sites are numbered 1 through n. The unused edge on either side of
this interval has coefficient zero. -/
structure Chain (n : ℕ) where
  v : ℕ → ℝ
  t : ℕ → ℝ
  left : t 0 = 0
  right : t n = 0

variable {n : ℕ} {A : Chain n}

/-- A simultaneous bound on the diagonal and hopping amplitudes. -/
structure Bounded (A : Chain n) (M : ℝ) : Prop where
  one : 1 ≤ M
  diag : ∀ i, 1 ≤ i → i ≤ n → |A.v i| ≤ M
  edge : ∀ i, i ≤ n → |A.t i| ≤ M

/-- A symmetric resolvent with a common numerator factor ε. -/
structure Green (A : Chain n) (R : Type*) [CommRing R] [Algebra ℝ R] where
  z : R
  ε : R
  g : ℕ → ℕ → R
  symm : ∀ i j, g i j = g j i
  row : ∀ i j, 1 ≤ i → i ≤ n →
    (z - algebraMap ℝ R (A.v i)) * g i j =
      algebraMap ℝ R (A.t (i - 1)) * g (i - 1) j +
      algebraMap ℝ R (A.t i) * g (i + 1) j + if i = j then ε else 0

namespace Green

variable {R : Type*} [CommRing R] [Algebra ℝ R] (P : Green A R)

local notation "ι" => algebraMap ℝ R

lemma column (i j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) :
    (P.z - ι (A.v j)) * P.g i j =
      ι (A.t (j - 1)) * P.g i (j - 1) + ι (A.t j) * P.g i (j + 1) +
        if i = j then P.ε else 0 := by
  rw [P.symm i, P.row _ _ hj hjn, P.symm _ i, P.symm (j + 1) i]
  simp only [eq_comm]

/-- Product at the left end of an interval. -/
def U (i j : ℕ) := ι (A.t i) * P.g i j * P.g (i + 1) j

/-- Product at the right end of an interval. -/
def V (i j : ℕ) := ι (A.t (j - 1)) * P.g i j * P.g i (j - 1)

/-- Move both endpoints inwards in the second factor. -/
def W (i j : ℕ) :=
  ι (A.t i) * ι (A.t (j - 1)) * P.g i j * P.g (i + 1) (j - 1)

/-- Move opposite endpoints in the two factors. -/
def X (i j : ℕ) :=
  ι (A.t i) * ι (A.t (j - 1)) * P.g i (j - 1) * P.g (i + 1) j

@[simp] lemma U_zero (j : ℕ) : P.U 0 j = 0 := by simp [U, A.left]
@[simp] lemma V_end (i : ℕ) : P.V i (n + 1) = 0 := by simp [V, A.right]
@[simp] lemma W_end (i : ℕ) : P.W i (n + 1) = 0 := by simp [W, A.right]
@[simp] lemma X_end (i : ℕ) : P.X i (n + 1) = 0 := by simp [X, A.right]

variable {i j : ℕ}

private lemma left_eq (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n) :
    (P.z - ι (A.v i)) * P.g i j =
      ι (A.t (i - 1)) * P.g (i - 1) j + ι (A.t i) * P.g (i + 1) j := by
  simpa [hij.ne] using P.row i j hi (hij.le.trans hj)

private lemma right_eq (hij : i < j) (hj : j ≤ n) :
    (P.z - ι (A.v j)) * P.g i j =
      ι (A.t (j - 1)) * P.g i (j - 1) + ι (A.t j) * P.g i (j + 1) := by
  simpa [hij.ne] using P.column i j (by omega) hj

theorem U_step (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n) :
    P.U i j = (P.z - ι (A.v i)) * P.g i j ^ 2 - P.U (i - 1) j := by
  unfold U
  rw [Nat.sub_add_cancel hi]
  linear_combination -P.g i j * P.left_eq hi hij hj

theorem V_step (hij : i < j) (hj : j ≤ n) :
    P.V i j = (P.z - ι (A.v j)) * P.g i j ^ 2 - P.V i (j + 1) := by
  unfold V
  rw [Nat.add_sub_cancel]
  linear_combination -P.g i j * P.right_eq hij hj

omit [Algebra ℝ R] in
private lemma sq_step {a b c g l r : R} (h : a * g = b * l + c * r) :
    a ^ 2 * g ^ 2 = c ^ 2 * r ^ 2 + 2 * (a * (b * l * g)) - b ^ 2 * l ^ 2 := by
  linear_combination (a * g - b * l + c * r) * h

/-- The same squared entry gives two equations, one per endpoint. -/
theorem square_left (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n) :
    (P.z - ι (A.v i)) ^ 2 * P.g i j ^ 2 =
      ι (A.t i) ^ 2 * P.g (i + 1) j ^ 2 +
      2 * ((P.z - ι (A.v i)) * P.U (i - 1) j) -
      ι (A.t (i - 1)) ^ 2 * P.g (i - 1) j ^ 2 := by
  unfold U
  rw [Nat.sub_add_cancel hi]
  exact sq_step (P.left_eq hi hij hj)

theorem square_right (hij : i < j) (hj : j ≤ n) :
    (P.z - ι (A.v j)) ^ 2 * P.g i j ^ 2 =
      ι (A.t (j - 1)) ^ 2 * P.g i (j - 1) ^ 2 +
      2 * ((P.z - ι (A.v j)) * P.V i (j + 1)) -
      ι (A.t j) ^ 2 * P.g i (j + 1) ^ 2 := by
  unfold V
  rw [Nat.add_sub_cancel]
  exact sq_step (by rw [P.right_eq hij hj, add_comm])

/-- The first of the two recursions for the product with moved endpoints. -/
theorem W_step (hij : i + 1 < j) (hj : j ≤ n) :
    P.W i j = (P.z - ι (A.v j)) * P.U i j - P.X i (j + 1) := by
  unfold W U X
  rw [Nat.add_sub_cancel]
  linear_combination -(ι (A.t i) * P.g i j) * P.right_eq hij hj

theorem X_step (hij : i < j) (hj : j ≤ n) :
    P.X i j = (P.z - ι (A.v j)) * P.U i j - P.W i (j + 1) := by
  unfold X U W
  rw [Nat.add_sub_cancel]
  linear_combination -(ι (A.t i) * P.g (i + 1) j) * P.right_eq hij hj

/-- At neighboring sites the source term is the desired first
off-diagonal, multiplied by the hopping across that edge. -/
theorem edge_step (hi : i + 1 ≤ n) :
    ι (A.t i) * (P.ε * P.g i (i + 1)) =
      (P.z - ι (A.v (i + 1))) * P.U i (i + 1) - P.X i (i + 1 + 1) -
        ι (A.t i) ^ 2 * P.g i (i + 1) ^ 2 := by
  have h := P.column (i + 1) (i + 1) (by omega) hi
  simp only [eq_self, ite_true, Nat.add_sub_cancel, P.symm (i + 1) i] at h
  unfold U X
  rw [Nat.add_sub_cancel]
  linear_combination -(ι (A.t i) * P.g i (i + 1)) * h

end Green

end Mbl.Jacobi
