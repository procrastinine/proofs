module

public import Kpz.Profile.WaveSquareDirection

/-!
# Drift coefficients of the normalized trace

Writing a drift in coordinates scaled by the square root of the
dimension, the trace pairing has one coefficient per matrix entry.
Their Euclidean norm is invariant under a unitary change to a
Hermitian basis. Dropping the scalar coordinate can only decrease it.
-/

@[expose] public section

noncomputable section

open Real Matrix
open scoped ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Square

variable {m : ℕ}

abbrev Coefficients (m : ℕ) := EuclideanSpace ℂ (Fin m × Fin m)

def entryVector (X : Operator m) : Coefficients m := WithLp.toLp 2 fun p => X p.2 p.1

def coefficients (X : Operator m) : Coefficients m :=
  (((m:ℝ)*√m)⁻¹:ℝ) • entryVector X

private lemma column_norm (X : Operator m) :
    ((‖entryVector X‖^2:ℝ):ℂ) = trace (star X * X) := by
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type,trace]
  simp only [Complex.ofReal_sum,diag_apply,Matrix.mul_apply,star_eq_conjTranspose,conjTranspose_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change ((‖X j i‖^2:ℝ):ℂ) = conj (X j i) * X j i
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]

lemma coefficients_size (X : Operator m) (hm : 0 < m) :
    (m:ℝ)^2 * ‖coefficients X‖^2 = direction X := by
  have hh : 0 < (m:ℝ) := by positivity
  have he : direction X = (m:ℝ)⁻¹*‖entryVector X‖^2 := by
    apply Complex.ofReal_injective
    rw [direction_eq,normalized,Complex.ofReal_mul,column_norm,Complex.ofReal_inv,
      Complex.ofReal_natCast]
  rw [he,coefficients,norm_smul,Real.norm_of_nonneg (by positivity),
    mul_pow,inv_pow,mul_pow,Real.sq_sqrt hh.le]
  field_simp

end Kpz.Profile.UniformColour.Certificate.Square
