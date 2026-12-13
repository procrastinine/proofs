module

public import Squeezing.SharpPressureLog

@[expose] public section

/-!
# A comparison of quantum and measured resolvents

For a Hermitian test B the quadratic expression
2 Tr ρB − t Tr ρB² − Tr τB² is bounded by completing a square
between each pair of eigenvectors of the two densities. Choosing
B diagonal in the measurement basis gives the classical resolvent.
The positive reference τ need not have trace one.
-/

noncomputable section
namespace Squeezing.SharpPressure

open ChainOperators GuardHilbert GraphEnergy.Thermal HybridGibbs Mixed
open Ward GibbsSymmetry Finset
open Velocity (spectral spectral_level spectral_move)
open scoped InnerProductSpace

variable {N : ℕ} {ρ τ B : Op N} {ι κ : Type*} [Fintype ι] [Fintype κ]
  {b : OrthonormalBasis κ ℂ (Space N)} {q : κ → ℝ} {t : ℝ}

theorem scalar_square {r s : ℝ} (hr : 0 ≤ r) (hs : 0 < s) (ht : 0 ≤ t) (z y : ℂ) :
    2*r*(z*y).re - t*r*‖y‖^2 - s*‖y‖^2 ≤ ‖z‖^2 * slope r s t := by
  have hh := Complex.re_le_norm (z*y)
  rw [norm_mul] at hh
  have hp : 0 < s+t*r := by positivity
  rw [slope,←mul_div_assoc,le_div_iff₀ hp]
  linear_combination (2*r*(s+t*r))*hh + sq_nonneg (r*‖z‖-(s+t*r)*‖y‖)

theorem row (hB : B.toLinearMap.IsSymmetric)
    (he : ∀ i, τ (b i) = (q i:ℂ) • b i) (hq : ∀ i, 0 < q i)
    {r : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (v : Space N) :
    2*r*expval B v - t*r*expval (B^2) v - expval τ (B v) ≤
      ∑ j, ‖⟪v,b j⟫_ℂ‖^2 * slope r (q j) t := by
  have hb : expval (B^2) v = ‖B v‖^2 := by
    rw [expval,sq,mul_apply_eq_comp,←show ⟪B v,B v⟫_ℂ = ⟪v,B (B v)⟫_ℂ from hB _ _,norm_square]
  rw [hb,diagonal_form _ b q he,expval,←b.sum_inner_mul_inner v (B v),
    Complex.re_sum,←b.sum_sq_norm_inner_right (B v),Finset.mul_sum,Finset.mul_sum,
    ←sum_sub_distrib,←sum_sub_distrib]
  exact sum_le_sum fun j _ => scalar_square hr (hq j) ht _ _

theorem form_trace (hB : B.toLinearMap.IsSymmetric) (τ : Op N)
    (c : OrthonormalBasis ι ℂ (Space N)) :
    ∑ i, expval τ (B (c i)) = mean τ (B^2) := by
  rw [mean,sq,←mul_assoc,cyclic (τ*B),trace_basis _ c,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_apply_eq_comp,mul_apply_eq_comp]
  exact congrArg Complex.re (hB _ _)

theorem form_bound (d : Density ρ) (hB : B.toLinearMap.IsSymmetric)
    (he : ∀ j, τ (b j) = (q j:ℂ) • b j) (hq : ∀ j, 0 < q j) (ht : 0 ≤ t) :
    2*mean ρ B - t*mean ρ (B^2) - mean τ (B^2) ≤
      ∑ z : Fin (2^N) × κ, ‖⟪d.basis z.1,b z.2⟫_ℂ‖^2 * slope (d.p z.1) (q z.2) t := by
  rw [d.diagonal,d.diagonal,←form_trace hB _ d.basis,Finset.mul_sum,Finset.mul_sum,
    ←sum_sub_distrib,←sum_sub_distrib,Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => ?_
  rw [←mul_assoc,←mul_assoc t]
  exact row hB he hq (d.p_nonneg i) ht _

theorem form_spectral (σ : Op N) (c : OrthonormalBasis ι ℂ (Space N)) (f : ι → ℝ) :
    mean σ ((spectral c f)^2) = ∑ i, expval σ (c i) * (f i)^2 := by
  apply Density.mean_eigen c
  intro i
  rw [sq,mul_apply_eq_comp,spectral_level,map_smul,spectral_level,smul_smul,←sq,
    Complex.ofReal_pow]

theorem slope_test {r s : ℝ} (hr : 0 ≤ r) (hs : 0 < s) (ht : 0 ≤ t) :
    slope r s t = 2*(r*(r/(s+t*r))) - t*(r*(r/(s+t*r))^2) - s*(r/(s+t*r))^2 := by
  have : 0 < s+t*r := by positivity
  rw [slope]
  field_simp
  ring

theorem resolvent (d : Density ρ) (c : OrthonormalBasis ι ℂ (Space N))
    (he : ∀ j, τ (b j) = (q j:ℂ) • b j) (hq : ∀ j, 0 < q j)
    (hc : ∀ i, 0 < expval τ (c i)) (ht : 0 ≤ t) :
    ∑ i, slope (expval ρ (c i)) (expval τ (c i)) t ≤
      ∑ z : Fin (2^N) × κ, ‖⟪d.basis z.1,b z.2⟫_ℂ‖^2 * slope (d.p z.1) (q z.2) t := by
  let f := fun i => expval ρ (c i)/(expval τ (c i)+t*expval ρ (c i))
  have hB : (spectral c f).toLinearMap.IsSymmetric :=
    fun v w => (spectral_move c f v w).symm
  apply le_of_eq_of_le _ (form_bound d hB he hq ht)
  rw [Density.mean_eigen c (spectral_level c f),form_spectral,form_spectral,
    Finset.mul_sum,Finset.mul_sum,←sum_sub_distrib,←sum_sub_distrib]
  exact sum_congr rfl fun i _ => slope_test (d.nonneg _) (hc i) ht

end Squeezing.SharpPressure
