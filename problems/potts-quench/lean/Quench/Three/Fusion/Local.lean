module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# The three-colour fusion rule on a single site

We work with polynomial entries after clearing the common denominator.
Both transfers are expressed in the basis of two projected colour vectors.
All statements hold over every field of characteristic zero.
-/

@[expose] public section
noncomputable section
open Matrix

namespace Quench.Potts.Three

abbrev Colour := Fin 3
abbrev Plane := Fin 2
abbrev Pair := Fin 4

variable {K : Type*} [Field K] [CharZero K]

def g : Matrix Colour Plane K := !![1, 0; 0, 1; -1, -1]

def fst : Pair → Plane := ![0,0,1,1]
def snd : Pair → Plane := ![0,1,0,1]

def entry (a b : Colour) : K := if a = b then 1 else 0

/-- The projection of a colour against another projected colour in the
basis with Gram matrix of diagonal 2/3 and off-diagonal −1/3. -/
def dual (a : Colour) (i : Plane) : K :=
  (2 * g a i - g a (1-i)) / 3

def denom (u : K) : K := (3+u)^2 * (1-u)^2

/-- The matrix for the two shifted rows, times the common denominator. -/
def R (u : K) (a b : Colour) : Matrix Colour Colour K := Matrix.of fun k j =>
  3 * (1+u-2*u*entry k a) * (-2+(3-u)*entry k b) *
    ((1+u)*entry j a-2*u/3) * (-2*entry j b+(3-u)/3)

/-- A tensor product of the two local matrices, before summing the
intermediate colour. The diagonal blocks vanish. -/
def term (u : K) (a b c : Colour) (i j : Pair) : K :=
  if c = a ∨ c = b then 0 else
    ((3+u)*g a (fst i) + (3-u)*g c (fst i)) *
    ((3-u)*dual a (fst j) + (3+u)*dual c (fst j)) *
    (2*g c (snd i) + (1-u)*g b (snd i)) *
    ((1-u)*dual c (snd j) + 2*dual b (snd j))

def D (u : K) (a b : Colour) : Matrix Pair Pair K :=
  Matrix.of fun i j => ∑ c, term u a b c i j

/-- Columns are (gₐ₋₁ − gₐ₊₁) ⊗ gₐ in the chosen basis. -/
def P : Matrix Pair Colour K :=
  !![-1, 0, 1; 0, 2, 1; -2, 0, -1; 0, 1, -1]

def W : Matrix Unit Pair K := Matrix.of fun _ => ![1,-1/2,-1/2,1]

set_option maxHeartbeats 18000000 in
/-- The tensor product has a three-dimensional invariant subspace.
The induced three-colour transfer has a minus sign on each site. -/
theorem intertwine (u : K) (a b : Colour) :
    D u a b * (P (K := K)) = -(P (K := K) * R u a b) := by
  ext i j
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    simp only [Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_three,
      Fin.sum_univ_four, D, R, Matrix.of_apply] <;>
    norm_num [P, term, entry, dual, fst, snd, g, Matrix.vecHead, Matrix.vecTail] <;> ring

set_option maxHeartbeats 6000000 in
theorem quotient (u : K) (a b : Colour) :
    W (K := K) * D u a b = (denom u * entry a b) • (W (K := K)) := by
  ext i j
  fin_cases a <;> fin_cases b <;> fin_cases j <;>
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_three,
      Fin.sum_univ_four, D, Matrix.of_apply] <;>
    norm_num [W, term, entry, dual, denom, fst, snd, g, Matrix.vecHead, Matrix.vecTail] <;> ring

end Quench.Potts.Three
