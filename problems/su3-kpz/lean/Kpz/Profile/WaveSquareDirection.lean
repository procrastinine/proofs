module

public import Kpz.Profile.WaveSquareProduct
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# The scalar mean controlled by the commutator

The length of a matrix on a uniform unit vector has mean square given
by its normalized trace against its adjoint. For the derivative of a
relative trace, this quantity need only be retained for the second
loop. The other factors can be estimated in operator norm.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Kpz.Profile.UniformColour.Certificate.Square

variable {m : ℕ}

def direction (X : Operator m) : ℝ := (normalized (star X * X)).re

private lemma trace_positive (X : Operator m) : 0 ≤ normalized (star X * X) := by
  rw [normalized]
  exact mul_nonneg (by positivity) (posSemidef_conjTranspose_mul_self X).trace_nonneg

theorem direction_nonneg (X : Operator m) : 0 ≤ direction X :=
  (Complex.nonneg_iff.mp (trace_positive X)).1

theorem direction_eq (X : Operator m) : (direction X:ℂ) = normalized (star X * X) := by
  apply Complex.ext
  · rfl
  exact (Complex.nonneg_iff.mp (trace_positive X)).2

theorem direction_bound (X : Operator m) (hm : 0 < m) : direction X ≤ ‖extreme X‖^2 := by
  calc
    _ ≤ ‖normalized (star X * X)‖ := Complex.re_le_norm _
    _ ≤ ‖star X * X‖ := normalized_le _ hm
    _ = ‖X‖^2 := by rw [CStarRing.norm_star_mul_self,pow_two]
    _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) (by
      rw [Real.norm_eq_abs]
      exact (le_max_left _ _).trans (le_abs_self _)) 2

lemma direction_star (X : Operator m) : direction (star X) = direction X := by
  rw [direction,star_star,normalized,trace_mul_comm]
  rfl

theorem direction_left (X Y : Operator m) : direction (X*Y) ≤ ‖X‖^2 * direction Y := by
  have he := CStarAlgebra.star_left_conjugate_le_norm_smul Y (star X * X)
    (IsSelfAdjoint.star_mul_self X)
  rw [CStarRing.norm_star_mul_self,← pow_two] at he
  have hh : star (X*Y) * (X*Y) ≤ ‖X‖^2 • (star Y * Y) := by
    simpa only [star_mul,mul_assoc] using he
  have hc := (Matrix.le_iff.mp hh).trace_nonneg
  rw [trace_sub,trace_smul,sub_nonneg] at hc
  have hf := mul_le_mul_of_nonneg_left hc (show (0:ℂ) ≤ (m:ℂ)⁻¹ by positivity)
  rw [mul_smul_comm,Complex.le_def,Complex.smul_re,smul_eq_mul] at hf
  exact hf.1

theorem direction_right (X Y : Operator m) : direction (X*Y) ≤ ‖Y‖^2 * direction X := by
  rw [← direction_star (X*Y),star_mul]
  simpa only [direction_star,norm_star] using direction_left (star Y) (star X)

/-- The matrix in the first variation is the conjugate of the
relative product, with the trace pairing taken in cyclic order. -/
theorem direction_product (A B V : Operator m) :
    direction (V⁻¹ * B * A⁻¹ * V) ≤ Variation.product
      ![extreme V,extreme A,extreme V,extreme B] (direction B) := by
  have hv : ‖V‖ ≤ ‖extreme V‖ := (le_max_left _ _).trans (Real.le_norm_self _)
  have hw : ‖V⁻¹‖ ≤ ‖extreme V‖ := (le_max_right _ _).trans (Real.le_norm_self _)
  have ha : ‖A⁻¹‖ ≤ ‖extreme A‖ := (le_max_right _ _).trans (Real.le_norm_self _)
  apply (direction_right _ _).trans
  apply le_trans (mul_le_mul_of_nonneg_left (direction_right _ _) (sq_nonneg _))
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (direction_left _ _) (sq_nonneg _)) (sq_nonneg _))
  simp only [Variation.product,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  rw [mul_pow,mul_pow,mul_assoc,mul_assoc]
  have hb := direction_nonneg B
  gcongr
  exact hw

end Kpz.Profile.UniformColour.Certificate.Square
