module

public import Squeezing.WeakAxisPairsShellGraph

@[expose] public section

/-!
# Energy and symmetry of the truncated input

Projection onto energies at most h only removes positive energies
when h is positive. In particular a state of zero mean energy has
a nonpositive energy form after the projection.
-/

noncomputable section
namespace Squeezing.WeakAxis
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture GraphEnergy Mixed QuarticThermal
open scoped ComplexConjugate InnerProductSpace
open Complex (I)
variable {N : ℕ} {b : ℕ} {g a h : ℝ} {v w : Space N}

namespace Pairs
open Radius (occ occ_star occ_eval occ_sq occ_nn occ_commute number number_eval number_nn move)
open GibbsSymmetry (mul_scalar scalar_mul)
variable {W : Mat N} {i j k l : Fin N} {ℓ : ℝ}


namespace Shell
open Velocity (spectral spectral_coeff spectral_level spectral_sq spectral_move)
variable {ι : Type*} [Fintype ι] {H : Op N}
  {B : OrthonormalBasis ι ℂ (Space N)} {E : ι → ℝ} {A : ℝ}

theorem below_mean (he : ∀ i, H (B i) = (E i:ℂ) • B i) (hh : 0 ≤ h) (v : Space N) :
    expval H (below B E h v) ≤ expval H v := by
  rw [Ward.diagonal_form H B E he,Ward.diagonal_form H B E he,below]
  refine sum_le_sum fun i _ => ?_
  rw [spectral_coeff]
  split
  · simp
  · rename_i hx
    simp only [Complex.ofReal_zero,zero_mul,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact mul_nonneg (hh.trans (not_le.mp hx).le) (sq_nonneg _)

theorem below_bound (he : ∀ i, H (B i) = (E i:ℂ) • B i) (hh : 0 ≤ h)
    (hlo : ∀ v : Space N, -h*‖v‖^2 ≤ expval H v) (v : Space N) :
    ‖H (below B E h v)‖ ≤ h*‖below B E h v‖ := by
  have hl (i : ι) : -h ≤ E i := by
    have hz := hlo (B i)
    rw [expval,he,GraphDynamics.re_smul,Ward.norm_square,B.orthonormal.1 i] at hz
    simpa using hz
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,diagonal he,spectral_sq,←B.sum_sq_norm_inner_right (below B E h v),mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [below,spectral_coeff]
  split
  · rename_i hx
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact sq_le_sq.mpr (by rw [abs_of_nonneg hh]; exact abs_le.mpr ⟨hl i,hx⟩)
  · simp

theorem energy_plus {K : Op N} (hw : Regular W) (ho : K (plusX N) = 0)
    (hgen : H = K + (g:ℂ) • component Z W) :
    expval H (plusX N) = 0 := by
  have hz : expval K (plusX N) = 0 := by simp [expval,ho]
  rw [hgen,form_add,hz,zero_add,expval_rsmul,row_sum]
  refine mul_eq_zero_of_right _ (sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_)
  by_cases hi : i = j
  · subst j
    rw [hw.hollow,zero_mul]
  rw [correlation,expval,mul_apply_eq_comp,Trace.double_z,inner_smul_right,
    ←Radius.ket_up,HybridProduct.ket_inner,ite_eq_right (GraphSpin.Quench.double_ne hi)]
  simp

end Shell

end Pairs
end Squeezing.WeakAxis
