module

public import Mbl.Counting.Law

/-!
# Exponential moments of a measured charge difference

Left and right multiplication by an exponential of the measured
charge reweights every pair of outcomes. Taking the trace gives a
bound uniform over initial density matrices.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting

open Finset Matrix NormedSpace Mbl.TraceBasis Mbl.Memory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {K I : Type*} [Fintype K] [DecidableEq K] [Fintype I]
    {P : I → Matrix K K ℂ} {σ U M : Matrix K K ℂ} {m : I → ℝ}

/-- The charge whose measurement assigns the real reading m i to P i. -/
def charge (P : I → Matrix K K ℂ) (m : I → ℝ) := ∑ i, m i • P i

lemma charge_left (hp : Projective P) (m : I → ℝ) (i : I) :
    charge P m * P i = m i • P i := by
  classical
  rw [charge, Matrix.sum_mul, sum_eq_single_of_mem i (mem_univ i), smul_mul_assoc,
    hp.idempotent]
  exact fun j _ hne => by rw [smul_mul_assoc, hp.orthogonal j i hne, smul_zero]

lemma charge_right (hp : Projective P) (m : I → ℝ) (i : I) :
    P i * charge P m = m i • P i := by
  classical
  rw [charge, Matrix.mul_sum, sum_eq_single_of_mem i (mem_univ i), mul_smul_comm,
    hp.idempotent]
  exact fun j _ hne => by rw [mul_smul_comm, hp.orthogonal i j (Ne.symm hne), smul_zero]

private lemma exp_real_unit {A : Type*} [CStarAlgebra A] (r : ℝ) :
    exp (algebraMap ℝ A r) = Real.exp r • (1 : A) := by
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  rw [Real.exp_eq_exp_ℝ, ← map_exp (algebraMap ℝ A) (continuous_algebraMap _ _) r,
    Algebra.algebraMap_eq_smul_one]

lemma exp_charge_left (hp : Projective P) (m : I → ℝ) (s : ℝ) (i : I) :
    exp (s • charge P m) * P i = Real.exp (s * m i) • P i := by
  let A := Matrix K K ℂ
  let : NormedAlgebra ℚ (Matrix K K ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have h : SemiconjBy (P i) (algebraMap ℝ (Matrix K K ℂ) (s * m i)) (s • charge P m) := by
    rw [SemiconjBy, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc,
      charge_left hp, smul_smul]
  simpa only [exp_real_unit, mul_smul_comm, mul_one] using h.exp_right.eq.symm

lemma exp_charge_right (hp : Projective P) (m : I → ℝ) (s : ℝ) (i : I) :
    P i * exp (s • charge P m) = Real.exp (s * m i) • P i := by
  let : NormedAlgebra ℚ (Matrix K K ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have h : SemiconjBy (P i) (s • charge P m) (algebraMap ℝ (Matrix K K ℂ) (s * m i)) := by
    rw [SemiconjBy, Algebra.algebraMap_eq_smul_one, mul_smul_comm, charge_right hp,
      smul_mul_assoc, one_mul, smul_smul]
  simpa only [exp_real_unit, smul_mul_assoc, one_mul] using h.exp_right.eq

/-- Positive s weights transfers towards the left of the physical cut. -/
def moment (P : I → Matrix K K ℂ) (m : I → ℝ) (σ U : Matrix K K ℂ) (s : ℝ) :=
  ∑ i, ∑ j, Real.exp (s * (m j - m i)) * joint P σ U i j

def tilt {A : Type*} [CStarAlgebra A] (M U : A) (s : ℝ) : A :=
  exp (s • M) * U * exp ((-s) • M)

lemma reweight (hp : Projective P) (m : I → ℝ) (U σ : Matrix K K ℂ) (s : ℝ) (i j : I) :
    joint P σ (tilt (charge P m) U s) i j =
    Real.exp (2 * s * (m j - m i)) * joint P σ U i j := by
  have h : P j * tilt (charge P m) U s * P i =
      Real.exp (s * m j + -s * m i) • (P j * U * P i) := by
    rw [tilt, ← mul_assoc (P j), ← mul_assoc (P j), mul_assoc _ (exp _) (P i),
      exp_charge_right hp, exp_charge_left hp, smul_mul_assoc, smul_mul_assoc,
      mul_smul_comm, smul_smul, Real.exp_add]
  rw [joint, h, mass_smul, sq, ← Real.exp_add,
    show s * m j + -s * m i + (s * m j + -s * m i) = 2 * s * (m j - m i) by ring, joint]

theorem moment_le (hp : Projective P) (hσ : σ.PosSemidef) (ht : trace σ = 1)
    (m : I → ℝ) (U : Matrix K K ℂ) (s : ℝ) :
    moment P m σ U (2 * s) ≤ ‖tilt (charge P m) U s‖ ^ 2 := by
  simpa only [moment, reweight hp] using joint_norm_bound hp hσ ht (tilt (charge P m) U s)

end Mbl.Counting

