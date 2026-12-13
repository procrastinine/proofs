module

public import Mbl.Jacobi.JetResidue

/-!
# A rank-one resolvent jet

For repeated variations of one diagonal entry, the differentiated row
of the resolvent is obtained by multiplying the corresponding row at
the preceding order by a scalar. We allow one further variation in
an arbitrary matrix direction, retaining the exact multiplicities.
-/

@[expose] public section
noncomputable section

open Finset Matrix

namespace Mbl.Jacobi

variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R] [Algebra ℝ R]

local notation "ι" => algebraMap ℝ R

/-- An algebra-valued functional on real vectors. -/
abbrev Row (I R : Type*) [CommRing R] [Algebra ℝ R] := (I → ℝ) →ₗ[ℝ] R

namespace Row

/-- A left inverse and its first derivative in the direction V. -/
structure Variation (z : R) (A V : Matrix I I ℝ) (G W : I → Row I R) : Prop where
  base : ∀ i v, z * G i v - G i (A *ᵥ v) = ι (v i)
  change : ∀ i v, z * W i v - W i (A *ᵥ v) = G i (V *ᵥ v)

def point (x : I) : I → ℝ := Pi.single x 1

lemma at_point (f : Row I R) (x : I) (v : I → ℝ) :
    f (Matrix.single x x 1 *ᵥ v) = ι (v x) * f (point x) := by
  have hh : Matrix.single x x 1 *ᵥ v = v x • point x := by
    rw [single_mulVec]
    funext i
    by_cases h : i = x <;> simp [point, h]
  rw [hh, map_smul, Algebra.smul_def]

variable {z : R} {A V : Matrix I I ℝ} (G W : I → Row I R) (x y : I)

/-- Repeated x derivatives of row y. -/
def repeatRow : ℕ → Row I R
  | 0 => G y
  | k+1 => (ι ((k+1:ℕ) : ℝ) * repeatRow k (point x)) • G x

/-- One variation of the repeated x derivatives. -/
def varyRow : ℕ → Row I R
  | 0 => W y
  | k+1 => (ι ((k+1:ℕ) : ℝ) * varyRow k (point x)) • G x +
      (ι ((k+1:ℕ) : ℝ) * repeatRow G x y k (point x)) • W x

omit [Fintype I] in
lemma repeat_succ (k : ℕ) (v : I → ℝ) :
    repeatRow G x y (k+1) v =
      ι (Nat.factorial (k+1) : ℝ) * (G y (point x) * G x (point x) ^ k * G x v) := by
  induction k generalizing v with
  | zero => simp [repeatRow]
  | succ k ih =>
    rw [repeatRow, LinearMap.smul_apply, smul_eq_mul, ih, Nat.factorial_succ (k+1),
      Nat.cast_mul, map_mul, pow_succ]
    ring

/-- The coefficient arising when a power of a repeated factor is differentiated. -/
def powerSlope (a : R) (k : ℕ) := ι (k : ℝ) * a ^ (k-1)

lemma powerSlope_succ (a : R) (k : ℕ) :
    powerSlope a (k+1) = powerSlope a k * a + a ^ k := by
  cases k with
  | zero => simp [powerSlope]
  | succ k =>
    simp only [powerSlope, Nat.succ_sub_one, Nat.cast_succ, map_add, map_one, pow_succ]
    ring

omit [Fintype I] in
lemma vary_succ (k : ℕ) (v : I → ℝ) :
    varyRow G W x y (k+1) v =
      ι (Nat.factorial (k+1) : ℝ) *
        (W y (point x) * G x (point x) ^ k * G x v +
          G y (point x) * G x (point x) ^ k * W x v +
          powerSlope (G x (point x)) k * G y (point x) * W x (point x) * G x v) := by
  induction k generalizing v with
  | zero => simp [varyRow, repeatRow, powerSlope]
  | succ k ih =>
    rw [varyRow, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      smul_eq_mul, smul_eq_mul, ih, repeat_succ, Nat.factorial_succ (k+1),
      Nat.cast_mul, map_mul, powerSlope_succ, pow_succ]
    ring

variable {G W}

lemma Variation.repeated (h : Variation z A V G W) (k : ℕ) (v : I → ℝ) :
    z * repeatRow G x y k v - repeatRow G x y k (A *ᵥ v) =
      (if k = 0 then ι (v y) else 0) +
      ι (k : ℝ) * repeatRow G x y (k-1) (Matrix.single x x 1 *ᵥ v) := by
  cases k with
  | zero => simpa [repeatRow] using h.base y v
  | succ k =>
    rw [repeatRow, LinearMap.smul_apply, LinearMap.smul_apply,
      smul_eq_mul, smul_eq_mul, ite_eq_right (Nat.succ_ne_zero _),
      Nat.add_sub_cancel, at_point]
    linear_combination (ι ((k+1:ℕ) : ℝ) * repeatRow G x y k (point x)) * h.base x v

lemma Variation.vary (h : Variation z A V G W) (k : ℕ) (v : I → ℝ) :
    z * varyRow G W x y k v - varyRow G W x y k (A *ᵥ v) =
      repeatRow G x y k (V *ᵥ v) +
      ι (k : ℝ) * varyRow G W x y (k-1) (Matrix.single x x 1 *ᵥ v) := by
  cases k with
  | zero => simpa [repeatRow, varyRow] using h.change y v
  | succ k =>
    rw [varyRow, repeatRow, Nat.add_sub_cancel, at_point]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    linear_combination (ι ((k+1:ℕ) : ℝ) * varyRow G W x y k (point x)) * h.base x v +
      (ι ((k+1:ℕ) : ℝ) * repeatRow G x y k (point x)) * h.change x v

end Row

end Mbl.Jacobi
