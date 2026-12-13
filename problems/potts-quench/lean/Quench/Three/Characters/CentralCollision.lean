module

public import Quench.Three.Characters.FourRelations
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Four phases with a central translation

For a pair of distinct translation eigenspaces, associativity
gives a linear identity for the diagonal block of inversion.
The determinant of two such identities factors into a scalar and
two polynomials in the central translation. We verify the factorization
over a field first and then evaluate it in an arbitrary commutative
algebra, allowing nilpotent elements.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.FourPhase.Central

open Polynomial

variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]

def mask (a c d : K) := a - (c+d) + c*d*a⁻¹

def coeff (U : R) (a b c d : K) :=
  U * algebraMap K R (a⁻¹*b⁻¹) + algebraMap K R (c*d*(a*b))

def slope (U : R) (a b c d : K) :=
  (2*coeff U a b c d - coeff U a a c d - coeff U b b c d) *
    algebraMap K R (mask a c d)

def offset (U : R) (a b c d : K) :=
  U * algebraMap K R (mask b c d * (c+d)) -
  U * algebraMap K R (mask a c d * (c+d)) +
  coeff U a b c d ^ 2 - coeff U b b c d * coeff U a b c d

def factor (a b c d : K) := (a-b)^2 * (a-c)^2 * (b-c) * (a-d) / (a^5*b^3*c^3)

def cross (U : R) (a b c d : K) :=
  slope U a b c d * offset U a c b d - slope U a c b d * offset U a b c d

theorem factor_ne {a b c d : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (had : a ≠ d) :
    factor a b c d ≠ 0 := by
  unfold factor
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hab))
    (pow_ne_zero _ (sub_ne_zero.mpr hac))) (sub_ne_zero.mpr hbc)) (sub_ne_zero.mpr had))
    (by positivity)

set_option maxHeartbeats 1000000 in
theorem cross_field {a b c d : K} (U : K)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h : a*b*c*d = 1) :
    cross U a b c d = factor a b c d * ((U^2-1)*(U-(d⁻¹)^2)) := by
  have he : d = (a*b*c)⁻¹ := eq_inv_of_mul_eq_one_right h
  rw [he,inv_inv]
  simp only [cross,slope,offset,mask,coeff,factor,Algebra.algebraMap_self_apply]
  field_simp
  ring

theorem cross_factor [Infinite K] {a b c d : K} (U : R)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h : a*b*c*d = 1) :
    cross U a b c d =
      algebraMap K R (factor a b c d) * ((U^2-1)*(U-algebraMap K R ((d⁻¹)^2))) := by
  have hp : cross (X:K[X]) a b c d =
      C (factor a b c d) * ((X^2-1)*(X-C ((d⁻¹)^2))) := by
    apply Polynomial.funext
    intro x
    simpa only [cross,slope,offset,coeff,algebraMap_eq,eval_sub,eval_mul,eval_add,eval_X,
      eval_C,eval_pow,eval_one,eval_ofNat,Algebra.algebraMap_self_apply] using
      cross_field x ha hb hc h
  have hx := congrArg (aeval U) hp
  simpa only [cross,slope,offset,coeff,algebraMap_eq,map_sub,map_mul,map_add,aeval_X,
      aeval_C,map_pow,map_one,map_ofNat] using hx

end Quench.Potts.FourPhase.Central
