module

public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Tactic.LinearCombination

/-!
# Complex Fourier modes of a unit-period function
-/

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace Quench.Bethe.Massive

variable {n j : ℕ} {r a b : ℝ} {z c : ℂ}

def harmonic (m : ℤ) (z : ℂ) := Complex.exp (2 * (π:ℂ) * Complex.I * m * z)

@[simp] theorem harmonic_zero (z : ℂ) : harmonic 0 z = 1 := by simp [harmonic]

theorem harmonic_pos (j : ℕ) (z : ℂ) : harmonic j z = harmonic 1 z ^ j := by
  rw [harmonic,harmonic,← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem harmonic_neg (m : ℤ) (z : ℂ) : harmonic (-m) z = harmonic m (-z) := by
  simp [harmonic]

theorem harmonic_add (m : ℤ) (z w : ℂ) :
    harmonic m (z+w) = harmonic m z * harmonic m w := by
  simp only [harmonic,mul_add,Complex.exp_add]

theorem harmonic_scale (m : ℤ) (z : ℂ) : harmonic m z = harmonic 1 (m*z) := by
  simp [harmonic,mul_assoc]

theorem harmonic_mul (m : ℤ) (z : ℂ) : harmonic m z * harmonic m (-z) = 1 := by
  rw [← harmonic_add,add_neg_cancel]
  simp [harmonic]

theorem harmonic_norm (m : ℤ) (z : ℂ) : ‖harmonic m z‖ = exp (-2 * π * m * z.im) := by
  rw [harmonic,Complex.norm_exp]
  congr 1
  simp

theorem harmonic_one_iff (z : ℂ) : harmonic 1 z = 1 ↔ ∃ k : ℤ, z = k := by
  rw [harmonic,Complex.exp_eq_one_iff]
  have hp : (π:ℂ) ≠ 0 := by exact_mod_cast pi_pos.ne'
  simp only [Int.cast_one,mul_one]
  refine exists_congr fun k => ?_
  rw [mul_comm (k:ℂ),mul_right_inj' (mul_ne_zero (mul_ne_zero two_ne_zero hp) Complex.I_ne_zero)]

@[simp] theorem harmonic_int (m k : ℤ) : harmonic m k = 1 := by
  rw [harmonic_scale,harmonic_one_iff]
  exact ⟨m*k,by push_cast; rfl⟩

@[simp] theorem harmonic_nat (m : ℤ) (j : ℕ) : harmonic m j = 1 := by
  simpa using harmonic_int m j

theorem harmonic_periodic (m : ℤ) : Function.Periodic (harmonic m) 1 := by
  intro z
  rw [harmonic_add]
  simpa using congrArg (harmonic m z * ·) (harmonic_int m 1)

end Quench.Bethe.Massive
end
