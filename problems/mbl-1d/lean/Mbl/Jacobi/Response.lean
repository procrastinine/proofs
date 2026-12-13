module

public import Mbl.Jacobi.Cut
public import Mbl.Jacobi.Moments

/-!
# Resolvent responses and commutators

Differentiate the scalar square of an off-diagonal resolvent entry
repeatedly at the first site. A further entry derivative produces a
symmetric matrix. Its commutator vanishes away from the two sites.
For a second matrix the commutator is concentrated on the first
site, where it is determined by the row at the preceding order.
-/

@[expose] public section
noncomputable section

namespace Mbl.Jacobi

variable {n : ℕ} {A : Chain n}

namespace Chain

/-- Tridiagonal action in site coordinates. -/
def action (A : Chain n) (f : ℕ → ℝ) (i : ℕ) :=
  A.v i * f i + A.t (i-1) * f (i-1) + A.t i * f (i+1)

/-- The entry of the commutator with a real matrix. -/
def commutator (A : Chain n) (B : ℕ → ℕ → ℝ) (i j : ℕ) :=
  A.action (fun a => B a j) i - A.action (B i) j

lemma commutator_add (A : Chain n) (B C : ℕ → ℕ → ℝ) (i j : ℕ) :
    A.commutator (fun i j => B i j + C i j) i j =
      A.commutator B i j + A.commutator C i j := by
  unfold commutator action
  ring

end Chain

namespace Green

variable {R : Type*} [CommRing R] [Algebra ℝ R] (P : Green A R) (L : R →ₗ[ℝ] ℝ)
    {x y i j : ℕ}

local notation "ι" => algebraMap ℝ R

/-- Integrand for a derivative in the first site potential, with
factorial multiplicities removed. -/
def factor (x y k : ℕ) := P.g x y ^ 2 * P.g x x ^ k

def link (x y k : ℕ) := P.g x y * P.g x x ^ k

def correction (x y k : ℕ) := ι (k : ℝ) * P.factor x y (k-1)

/-- A rank-one term with a common spectral factor. -/
def middle (F : R) (x y i j : ℕ) := L (F * P.g i x * P.g j y)

/-- Matrix of entry responses, before combining the two orientations
of a hopping derivative. -/
def response (x y k i j : ℕ) :=
  P.middle L (P.link x y k) x y i j + P.middle L (P.link x y k) y x i j +
  P.middle L (P.correction x y k) x x i j

/-- Corresponding matrix obtained by differentiating the product of
the scalar square with the full resolvent. -/
def bulk (x y k i j : ℕ) :=
  L (2 * P.factor x y k * P.g i j) + P.middle L (P.correction x y k) x x i j

lemma middle_symm (F : R) (x y i j : ℕ) : P.middle L F x y i j = P.middle L F y x j i := by
  rw [middle, middle, mul_right_comm]

lemma response_symm (x y k i j : ℕ) : P.response L x y k i j = P.response L x y k j i := by
  rw [response, response, P.middle_symm L _ x y, P.middle_symm L _ y x i j,
    P.middle_symm L _ x x i j, add_comm (P.middle _ _ y x j i)]

lemma bulk_symm (x y k i j : ℕ) : P.bulk L x y k i j = P.bulk L x y k j i := by
  rw [bulk, bulk, P.symm i j, P.middle_symm L _ x x i j]

lemma bulk_row (x y k i : ℕ) :
    P.bulk L x y k x i = (k+2 : ℝ) * L (P.factor x y k * P.g x i) := by
  rw [bulk, middle, correction, P.symm i x, mul_assoc 2, two_mul, map_add]
  have hh : ι (k : ℝ) * P.factor x y (k-1) * P.g x x * P.g x i =
      ι (k : ℝ) * (P.factor x y k * P.g x i) := by
    cases k with
    | zero => simp
    | succ k =>
      simp only [factor, Nat.succ_sub_one, pow_succ]
      ring
  rw [hh, map_coeff]
  ring

private lemma action_green (hε : P.ε = 1) (F : R)
    (hi : 1 ≤ i) (hin : i ≤ n) (j : ℕ) :
    A.action (fun a => L (F * P.g a j)) i =
      L (P.z * F * P.g i j) - (if i = j then L F else 0) := by
  have h := P.row i j hi hin
  rw [hε] at h
  have he : P.z * F * P.g i j =
      ι (A.v i) * (F * P.g i j) + ι (A.t (i-1)) * (F * P.g (i-1) j) +
        ι (A.t i) * (F * P.g (i+1) j) + F * (if i = j then 1 else 0) := by
    linear_combination F * h
  rw [Chain.action, he, map_add, map_add, map_add, map_coeff, map_coeff, map_coeff]
  split <;> simp

private lemma comm_green (hε : P.ε = 1) (F : R) (hi : 1 ≤ i) (hin : i ≤ n)
    (hj : 1 ≤ j) (hjn : j ≤ n) :
    A.commutator (fun a b => L (F * P.g a b)) i j = 0 := by
  rw [Chain.commutator, P.action_green L hε F hi hin,
    show (fun b => L (F * P.g i b)) = (fun b => L (F * P.g b i)) by
      funext b; rw [P.symm i b],
    P.action_green L hε F hj hjn, P.symm j i]
  simp only [eq_comm (a := j) (b := i), sub_self]

lemma comm_middle (hε : P.ε = 1) (F : R) (x y : ℕ) (hi : 1 ≤ i) (hin : i ≤ n)
    (hj : 1 ≤ j) (hjn : j ≤ n) :
    A.commutator (P.middle L F x y) i j =
      (if j = y then L (F * P.g i x) else 0) -
      (if i = x then L (F * P.g j y) else 0) := by
  have he : (fun a => P.middle L F x y a j) = (fun a => L (F * P.g j y * P.g a x)) := by
    funext a
    rw [P.middle_symm]
    rfl
  rw [Chain.commutator, he, P.action_green L hε _ hi hin]
  change _ - A.action (fun b => L (F * P.g i x * P.g b y)) j = _
  rw [P.action_green L hε _ hj hjn,
    show P.z * (F * P.g j y) * P.g i x = P.z * (F * P.g i x) * P.g j y by ring]
  ring

lemma comm_response (hε : P.ε = 1) (k : ℕ) (hi : 1 ≤ i) (hin : i ≤ n)
    (hj : 1 ≤ j) (hjn : j ≤ n) (hix : i ≠ x) (hiy : i ≠ y) (hjx : j ≠ x) (hjy : j ≠ y) :
    A.commutator (P.response L x y k) i j = 0 := by
  unfold response
  rw [Chain.commutator_add, Chain.commutator_add]
  simp only [P.comm_middle L hε _ _ _ hi hin hj hjn, hix, hiy, hjx, hjy, ite_false,
    sub_zero, add_zero]

lemma comm_bulk (hε : P.ε = 1) (x y k : ℕ) (hi : 1 ≤ i) (hin : i ≤ n)
    (hj : 1 ≤ j) (hjn : j ≤ n) (hix : i ≠ x) :
    A.commutator (P.bulk L x y k) i j =
      if j = x then (k : ℝ) * L (P.factor x y (k-1) * P.g x i) else 0 := by
  unfold bulk
  rw [Chain.commutator_add, P.comm_green L hε _ hi hin hj hjn,
    P.comm_middle L hε _ _ _ hi hin hj hjn, ite_eq_right hix, sub_zero, zero_add,
    correction, mul_assoc, map_coeff, P.symm i x]

end Green

end Mbl.Jacobi
