module

public import Mbl.LateTime.Fluctuation

/-!
# Comparing the two matrix norms

The trace in a state of low purity is stable under small changes
measured in Frobenius norm. Multiplication by a bounded operator on
either side costs only its operator norm.
-/

@[expose] public section
noncomputable section

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace Mbl.LateTime

open Memory Probability.Packet

variable {ι : Type*} [Fintype ι] (X Y : Matrix ι ι ℂ)

/-- Unnormalized Hilbert–Schmidt norm. -/
def frobeniusNorm (X : Matrix ι ι ℂ) := size (fun ij : ι × ι => X ij.2 ij.1)

lemma frobenius_nonneg : 0 ≤ frobeniusNorm X := size_nonneg _

lemma frobenius_columns : frobeniusNorm X ^ 2 = ∑ i, size (X.col i)^2 := by
  simp only [frobeniusNorm, size_sq, Fintype.sum_prod_type, Matrix.col_apply]

lemma trace_dot : (star X * Y).trace =
    star (fun ij : ι × ι => X ij.2 ij.1) ⬝ᵥ (fun ij => Y ij.2 ij.1) := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Matrix.star_apply,
    dotProduct, Pi.star_apply, Fintype.sum_prod_type]

lemma frobenius_trace : frobeniusNorm X^2 = (star X * X).trace.re := by
  rw [trace_dot, dot_self, ← Complex.ofReal_pow, Complex.ofReal_re]
  rfl

lemma frobenius_star : frobeniusNorm (star X) = frobeniusNorm X := by
  rw [← sq_eq_sq₀ (frobenius_nonneg _) (frobenius_nonneg _),
    frobenius_trace, frobenius_trace, star_star, trace_mul_comm]

theorem trace_frobenius : ‖(X * Y).trace‖ ≤ frobeniusNorm X * frobeniusNorm Y := by
  have hh : ‖(star (star X) * Y).trace‖ ≤ frobeniusNorm (star X) * frobeniusNorm Y := by
    rw [trace_dot]
    exact dot_bound _ _
  rwa [star_star, frobenius_star] at hh

lemma frobenius_add : frobeniusNorm (X + Y) ≤ frobeniusNorm X + frobeniusNorm Y := by
  let x := fun ij : ι × ι => X ij.2 ij.1
  let y := fun ij : ι × ι => Y ij.2 ij.1
  change size (x + y) ≤ size x + size y
  rw [size, WithLp.toLp_add]
  exact norm_add_le _ _

lemma frobenius_sub : frobeniusNorm (X - Y) ≤ frobeniusNorm X + frobeniusNorm Y := by
  let x := fun ij : ι × ι => X ij.2 ij.1
  let y := fun ij : ι × ι => Y ij.2 ij.1
  change size (x - y) ≤ size x + size y
  rw [size, WithLp.toLp_sub]
  exact norm_sub_le _ _

variable [DecidableEq ι]

theorem frobenius_mul_left : frobeniusNorm (X * Y) ≤ ‖X‖ * frobeniusNorm Y := by
  rw [← sq_le_sq₀ (frobenius_nonneg _) (mul_nonneg (norm_nonneg _) (frobenius_nonneg _)),
    mul_pow, frobenius_columns, frobenius_columns, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow, ← show X *ᵥ Y.col i = (X * Y).col i by rfl]
  exact pow_le_pow_left₀ (size_nonneg _) (size_mulVec _ _) _

theorem frobenius_mul_right : frobeniusNorm (X * Y) ≤ frobeniusNorm X * ‖Y‖ := by
  have hh := frobenius_mul_left (star Y) (star X)
  rwa [← star_mul, frobenius_star, frobenius_star, norm_star, mul_comm] at hh

lemma frobenius_diagonal (z : ι → ℂ) :
    frobeniusNorm (diagonal z)^2 = ∑ i, ‖z i‖^2 := by
  rw [frobenius_columns]
  refine sum_congr rfl fun i _ => ?_
  simp [size_sq, col_diagonal, Pi.single_apply, apply_ite norm, ite_pow]

lemma frobenius_coords {U : Matrix ι ι ℂ} (hU : U ∈ unitary (Matrix ι ι ℂ)) :
    frobeniusNorm (coords U X) = frobeniusNorm X := by
  have he : frobeniusNorm (coords U X)^2 = frobeniusNorm X^2 := by
    rw [frobenius_trace, frobenius_trace, ← coords_star, ← coords_mul hU, coords_trace hU]
  exact (sq_eq_sq₀ (frobenius_nonneg _) (frobenius_nonneg _)).mp he

lemma frobenius_unitary_left {U : Matrix ι ι ℂ} (hU : U ∈ unitary (Matrix ι ι ℂ)) :
    frobeniusNorm (U * X) = frobeniusNorm X := by
  rw [← sq_eq_sq₀ (frobenius_nonneg _) (frobenius_nonneg _), frobenius_trace, frobenius_trace,
    star_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (star U),
    (Unitary.mem_iff.mp hU).1, one_mul]

lemma frobenius_unitary_right {U : Matrix ι ι ℂ} (hU : U ∈ unitary (Matrix ι ι ℂ)) :
    frobeniusNorm (X * U) = frobeniusNorm X := by
  rw [← frobenius_star, star_mul, frobenius_unitary_left _ (Unitary.star_mem hU), frobenius_star]

end Mbl.LateTime
