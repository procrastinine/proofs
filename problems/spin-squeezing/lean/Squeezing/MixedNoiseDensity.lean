module

public import Squeezing.MixedNoiseGaussian
public import Mathlib.Analysis.InnerProductSpace.Positive

@[expose] public section

/-!
# Spin moments in an arbitrary density matrix

We use the Loewner order on the finite-spin space. A positive operator
of trace one defines a positive normalized expectation, so the second
moment of a Hermitian operator lies between the square of its mean and
the square of its operator norm.
-/

noncomputable section
namespace Squeezing.MixedNoise

open ChainOperators Exchange Conjecture Mixed GibbsSymmetry HybridGibbs
open scoped InnerProductSpace

variable {N : ℕ} {ρ A : Op N}

def cross (ρ : Op N) := 2/(N:ℝ)*mean ρ (jy N*jz N+jz N*jy N)
def magnetization (ρ : Op N) := 2/(N:ℝ)*mean ρ (jx N)
def secondX (ρ : Op N) := 4/(N:ℝ)*mean ρ ((jx N)^2)
def secondY (ρ : Op N) := 4/(N:ℝ)*mean ρ ((jy N)^2)
def secondZ (ρ : Op N) := 4/(N:ℝ)*mean ρ ((jz N)^2)

theorem mean_sub (ρ A B : Op N) : mean ρ (A-B) = mean ρ A - mean ρ B := by
  rw [mean,mul_sub,trace_sub,Complex.sub_re]
  rfl

theorem mean_one (ht : basisTrace ρ = 1) : mean ρ 1 = 1 := by
  rw [mean,mul_one,ht,Complex.one_re]

theorem mean_star_mul_nonneg (hρ : 0 ≤ ρ) (A : Op N) : 0 ≤ mean ρ (star A*A) := by
  have h := ContinuousLinearMap.nonneg_iff_isPositive.mp hρ
  let b := EuclideanSpace.basisFun (Config N) ℂ
  rw [mean,←mul_assoc,cyclic,trace_eq,LinearMap.trace_eq_sum_inner _ b,Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  change 0 ≤ (⟪b i,A (ρ (star A (b i)))⟫_ℂ).re
  rw [ContinuousLinearMap.star_eq_adjoint,←ContinuousLinearMap.adjoint_inner_left]
  exact h.re_inner_nonneg_right _

theorem mean_variance (hρ : 0 ≤ ρ) (ht : basisTrace ρ = 1)
    (hA : A.toLinearMap.IsSymmetric) : mean ρ A^2 ≤ mean ρ (A^2) := by
  have hs : star A = A := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hA
  have h := mean_star_mul_nonneg hρ (A-(mean ρ A:ℂ) • (1:Op N))
  rw [star_sub A ((mean ρ A:ℂ) • (1:Op N)),star_smul,Complex.star_def,Complex.conj_ofReal,star_one,hs,sub_mul,
    mul_sub,mul_sub,mul_scalar,scalar_mul,scalar_mul,mul_scalar,mul_one,one_mul,one_mul,
    mean_sub,mean_sub,mean_sub,mean_scale,mean_scale,mean_scale,mean_one ht] at h
  rw [sq A]
  linarith only [h]

theorem mean_square_le (hρ : 0 ≤ ρ) (ht : basisTrace ρ = 1)
    (hA : A.toLinearMap.IsSymmetric) : mean ρ (A^2) ≤ ‖A‖^2 := by
  have h := ContinuousLinearMap.nonneg_iff_isPositive.mp hρ
  obtain ⟨b,E,he⟩ := eigenbasis A hA
  have hp (i : Fin (2^N)) : |E i| ≤ ‖A‖ := by
    have hh := A.le_opNorm (b i)
    rw [he,norm_smul,b.norm_eq_one,Complex.norm_real,Real.norm_eq_abs,mul_one,mul_one] at hh
    exact hh
  calc
    _ ≤ ‖A‖^2 * (basisTrace ρ).re := by
      rw [mean,trace_eq,trace_eq,LinearMap.trace_eq_sum_inner _ b,
        LinearMap.trace_eq_sum_inner _ b,Complex.re_sum,Complex.re_sum,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      change (⟪b i,ρ (A (A (b i)))⟫_ℂ).re ≤ _
      rw [he,map_smul,he,smul_smul,map_smul,inner_smul_right,←Complex.ofReal_mul,
        Complex.re_ofReal_mul,←sq]
      apply mul_le_mul_of_nonneg_right _ (h.re_inner_nonneg_right (b i))
      rw [←sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hp i) _
    _ = _ := by rw [ht,Complex.one_re,mul_one]

theorem second_bound (hρ : 0 ≤ ρ) (ht : basisTrace ρ = 1)
    (hA : A.toLinearMap.IsSymmetric) (hn : ‖A‖ ≤ N/2) :
    0 ≤ 4/(N:ℝ)*mean ρ (A^2) ∧ 4/(N:ℝ)*mean ρ (A^2) ≤ N := by
  have h0 := (sq_nonneg _).trans (mean_variance hρ ht hA)
  have h1 := (mean_square_le hρ ht hA).trans (pow_le_pow_left₀ (norm_nonneg _) hn 2)
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ 4/(N:ℝ)*((N:ℝ)/2)^2 := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ N := by
      by_cases hN : (N:ℝ) = 0
      · simp [hN]
      · field_simp
        norm_num

theorem density_bounds (hN : 0 < N) (hρ : 0 ≤ ρ) (ht : basisTrace ρ = 1) :
    magnetization ρ ^ 2 ≤ 1 ∧
    (N:ℝ)*magnetization ρ ^ 2 ≤ secondX ρ ∧ secondX ρ ≤ N ∧
    0 ≤ secondY ρ ∧ secondY ρ ≤ N := by
  have hx : (jx N).toLinearMap.IsSymmetric := fun u v => jx_symmetric u v
  have hy : (jy N).toLinearMap.IsSymmetric := transverse_symmetric 1 0
  have hu := second_bound hρ ht hx (jx_norm N)
  have hv := second_bound hρ ht hy (transverse_norm N 1 0 (by norm_num))
  have h0 : 0 < (N:ℝ) := by positivity
  have hl : (N:ℝ)*magnetization ρ^2 ≤ secondX ρ := by
    unfold magnetization secondX
    rw [show (N:ℝ)*(2/N*mean ρ (jx N))^2 = 4/N*mean ρ (jx N)^2 by field_simp; ring]
    exact mul_le_mul_of_nonneg_left (mean_variance hρ ht hx) (by positivity)
  refine ⟨?_,hl,hu.2,hv⟩
  apply (mul_le_mul_iff_right₀ h0).mp
  rw [mul_one]
  exact hl.trans hu.2

end Squeezing.MixedNoise
