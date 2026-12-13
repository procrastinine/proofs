module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# A real algebra of resolvent entries

Only the inverse relation and the action of a residue functional on
powers of single poles will be needed. These assumptions hold for any
finite collection of real nodes with distinct positions, as is shown
by a construction using formal Laurent series.
-/

@[expose] public section
noncomputable section

namespace Mbl.Jacobi

/-- A common spectral parameter, its simple resolvent factors, and a
linear functional extracting simple pole coefficients with weights d. -/
structure Poles {I : Type*} (e d : I → ℝ) (R : Type*) [CommRing R] [Algebra ℝ R] where
  z : R
  g : I → R
  L : R →ₗ[ℝ] ℝ
  inv : ∀ i, (z - algebraMap ℝ R (e i)) * g i = 1
  simple : ∀ i, L (g i) = d i
  higher : ∀ i (k : ℕ), L (g i ^ (k+2)) = 0

namespace Poles

variable {I R : Type*} [CommRing R] [Algebra ℝ R] {e d : I → ℝ}
    (P : Poles e d R)

local notation "ι" => algebraMap ℝ R

lemma scalar (r : ℝ) (x : R) : P.L (ι r * x) = r * P.L x := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

lemma split (i j : I) : ι (e i - e j) * (P.g i * P.g j) = P.g i - P.g j := by
  rw [map_sub]
  linear_combination P.g i * P.inv j - P.g j * P.inv i

lemma split_with (i j : I) (x : R) :
    (e i - e j) * P.L (x * P.g i * P.g j) = P.L (x * P.g i) - P.L (x * P.g j) := by
  rw [← P.scalar, mul_assoc x, mul_left_comm, P.split, mul_sub, map_sub]

end Poles

end Mbl.Jacobi
