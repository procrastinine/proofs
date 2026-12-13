module

public import Squeezing.WardPreparedMean
public import Squeezing.WardAbsolute
public import Squeezing.GraphEnergyThermalEntropy

@[expose] public section

/-!
# Comparing two finite spin ensembles by their logarithms

A frame records an orthonormal basis diagonalizing a strictly positive
density together with its logarithm. Observables need not be Hermitian.
Their root mean squares and exponential moments use the positive
operator whose square is the Gram operator.
-/

noncomputable section
namespace Squeezing.ProductEnergy

open ChainOperators Conjecture GuardHilbert Mixed Ward Velocity
open GraphEnergy.Thermal
open scoped InnerProductSpace

variable {N : ℕ} {η ρ A B T : Op N}

abbrev rms (ρ T : Op N) := Ward.prepared ρ T

theorem rms_eq (h : 0 ≤ ρ) (T : Op N) : rms ρ T ^ 2 = mean ρ (star T*T) :=
  prepared_sq h

def D₂ (η A B : Op N) := rms η (A-B)

def Exponential (ρ T : Op N) (l M : ℝ) : Prop :=
  ∃ R : Op N, 0 ≤ R ∧ R^2 = star T*T ∧ mean ρ (NormedSpace.exp ((l:ℂ) • R)) ≤ M

structure Frame (ρ A : Op N) where
  ι : Type
  finite : Fintype ι
  basis : OrthonormalBasis ι ℂ (Space N)
  p : ι → ℝ
  pos : ∀ i, 0 < p i
  sum : ∑ i, p i = 1
  eigen : ∀ i, ρ (basis i) = (p i:ℂ) • basis i
  log_eigen : ∀ i, A (basis i) = (Real.log (p i):ℂ) • basis i

attribute [instance] Frame.finite

namespace Frame

variable (d : Frame ρ A)

theorem spectral_eq : spectral d.basis d.p = ρ := by
  apply on_basis d.basis
  intro i
  rw [spectral_level,d.eigen]

theorem log_eq : spectral d.basis (fun i => Real.log (d.p i)) = A := by
  apply on_basis d.basis
  intro i
  rw [spectral_level,d.log_eigen]

include d

theorem symmetric : ρ.toLinearMap.IsSymmetric := by
  rw [←d.spectral_eq]
  exact fun v w => (spectral_move _ _ v w).symm

theorem log_symmetric : A.toLinearMap.IsSymmetric := by
  rw [←d.log_eq]
  exact fun v w => (spectral_move _ _ v w).symm

theorem positive : 0 ≤ ρ := by
  apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
  refine ⟨d.symmetric,fun v => ?_⟩
  change 0 ≤ (⟪ρ v,v⟫_ℂ).re
  have hm : ⟪ρ v,v⟫_ℂ = ⟪v,ρ v⟫_ℂ := d.symmetric v v
  rw [hm]
  change 0 ≤ expval ρ v
  rw [diagonal_form _ d.basis d.p d.eigen]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (d.pos i).le (sq_nonneg _)

theorem trace : basisTrace ρ = 1 := by
  rw [trace_basis _ d.basis,←Complex.ofReal_one,←d.sum,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [d.eigen,inner_smul_right,inner_self_eq_norm_sq_to_K,d.basis.norm_eq_one]
  simp

theorem density : Density ρ := ⟨d.positive,d.trace⟩

theorem diagonal (T : Op N) : mean ρ T = ∑ i, d.p i * expval T (d.basis i) := by
  rw [mean,GibbsSymmetry.cyclic,trace_basis _ d.basis,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_apply_eq_comp,d.eigen,map_smul,inner_smul_right,Complex.re_ofReal_mul]
  rfl

theorem rms_eq (T : Op N) : rms ρ T ^ 2 = ∑ i, d.p i * ‖T (d.basis i)‖^2 := by
  rw [ProductEnergy.rms_eq d.positive,d.diagonal]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [expval,mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right,norm_square]

theorem exp_log : NormedSpace.exp A = ρ := by
  apply on_basis d.basis
  intro i
  rw [HybridGibbs.exp_eigen _ _ _ (d.log_eigen i),←Complex.ofReal_exp,
    Real.exp_log (d.pos i),d.eigen]

end Frame

end Squeezing.ProductEnergy
