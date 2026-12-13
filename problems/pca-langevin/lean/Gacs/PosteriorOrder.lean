import Gacs.OperatorRatio

/-!
# A conditional bound before the choice of input state

For a fixed classical record the effects `N r` correspond to different
error sets `bad r` in a simultaneous output measurement. The expansion
is applied to their positive exponential moment. No bound on the
probability of the whole record is required.
-/

open Finset Real
noncomputable section
namespace Gacs.LocalWeights

variable {V : Type*} [CStarAlgebra V] [PartialOrder V] [StarOrderedRing V]
  {ι X R : Type*} [DecidableEq ι] [DecidableEq X] [Fintype R]

structure Tilt (P : Footprints ι X) (N : R → V) (bad : R → Finset X) (z : ℝ) where
  positive : ∀ r, 0 ≤ N r
  pos : 0 < z
  L : Finset ι
  terms : Finset X → Finset ι → V
  control : ∀ s, P.control.Operator (terms s)
  change : ∀ s x A, x ∉ s → (∀ i ∈ A, x ∉ P.F i) → terms (insert x s) A = terms s A
  moment : ∀ s, Z (terms s) L = ∑ r, z ^ (s ∩ bad r).card • N r

namespace Tilt
variable {P : Footprints ι X} {N : R → V} {bad : R → Finset X} {z : ℝ}
  (T : Tilt P N bad z)

include T in
theorem moment_le (s : Finset X) :
    (∑ r, z ^ (s ∩ bad r).card • N r) ≤ exp (4 * P.δ) ^ s.card • ∑ r, N r := by
  simpa [T.moment] using Footprints.compare_region T.control T.change T.L s

include T in
theorem posterior (s : Finset X) :
    (∑ r ∈ univ.filter (fun r => s ⊆ bad r), N r) ≤
      (exp (4 * P.δ) / z) ^ s.card • ∑ r, N r := by
  have hz := T.pos
  have h : z ^ s.card • (∑ r ∈ univ.filter (fun r => s ⊆ bad r), N r) ≤
      exp (4 * P.δ) ^ s.card • ∑ r, N r := by
    rw [Finset.smul_sum,sum_filter]
    refine (sum_le_sum fun r _ => ?_).trans (T.moment_le s)
    split
    · rename_i h
      rw [inter_eq_left.mpr h]
    · exact smul_nonneg (by positivity) (T.positive r)
  refine le_trans (le_of_eq ?_) ((smul_le_smul_of_nonneg_left h
    (show 0 ≤ (z^s.card)⁻¹ by positivity)).trans_eq ?_)
  · rw [inv_smul_smul₀ (by positivity : z ^ s.card ≠ 0)]
  · rw [div_pow,div_eq_inv_mul,mul_smul]

end Tilt

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace Tilt

variable {I J : Type*} [Fintype I] [Fintype J]

/-- A purification with an arbitrary ancilla. An invertible normalization
of all effects by congruence can be absorbed in `B`. -/
def weight (B : Matrix I J ℂ) (A : Matrix I I ℂ) : ℝ :=
  (Bᴴ * A * B).trace.re

theorem weight_mono (B : Matrix I J ℂ) {A D : Matrix I I ℂ} (h : A ≤ D) :
    weight B A ≤ weight B D := by
  have h₁ := ((Matrix.le_iff.mp h).conjTranspose_mul_mul_same B).trace_nonneg
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.trace_sub] at h₁
  exact (Complex.le_def.mp (sub_nonneg.mp h₁)).1

theorem weight_smul (B : Matrix I J ℂ) (A : Matrix I I ℂ) (c : ℝ) :
    weight B (c • A) = c * weight B A := by
  simp [weight,Matrix.mul_smul,Matrix.smul_mul]

omit [Fintype R] in
theorem weight_sum (B : Matrix I J ℂ) (s : Finset R) (N : R → Matrix I I ℂ) :
    weight B (∑ r ∈ s, N r) = ∑ r ∈ s, weight B (N r) := by
  simp [weight,Matrix.mul_sum,Matrix.sum_mul,Matrix.trace_sum]

theorem conditioned [DecidableEq I] {P : Footprints ι X} {N : R → Matrix I I ℂ}
    {bad : R → Finset X} {z : ℝ} (T : Tilt P N bad z)
    (B : Matrix I J ℂ) (s : Finset X) :
    (∑ r ∈ univ.filter (fun r => s ⊆ bad r), weight B (N r)) ≤
      (exp (4 * P.δ) / z) ^ s.card * ∑ r, weight B (N r) := by
  simpa only [weight_smul,weight_sum] using weight_mono B (T.posterior s)

end Tilt
end Gacs.LocalWeights
