module

public import Squeezing.WeakAxisPairsFilter
public import Squeezing.GraphSpinAngleRadius
public import Squeezing.GraphSpinAngleResolution
public import Squeezing.GraphEnergyGaussianBalancePacketTwirl

@[expose] public section

/-!
# Charge selection for the tapered shift

Resolving the source charge leaves a single term of each sum. The
extreme charge subspaces have no outgoing term in one direction.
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


namespace Filter

open GraphDynamics
open GraphSpin (P P_commute Band)
open GraphSpin.Angle (shift shift_star shift_image shift_source shift_norm P_shift)
open GraphEnergy.Gaussian.Balance.Packet
  (C C_commute C_idem C_star C_charge P_C P_star Ladders)
open RotationSpectrum.Magnet (star_norm)
variable {p u z r : ℕ} {H K : Op N}
variable (s : Ladders N)

open ProductEnergy (raising Charged)
open GraphEnergy.Gaussian.Balance (site_next)
open GraphEnergy.Gaussian.Balance.Packet (C_mul C_zero)
open GraphSpin.Angle (charge_sum charge_parseval neutral_sum Step)
local notation "chargeAt" => GraphEnergy.Gaussian.Balance.site

theorem source_other (u : ℕ) (hz : z ≠ r) :
    profile s u z * C N r = 0 := by
  rw [←profile_source s u z,mul_assoc,C_mul hz,mul_zero]

theorem up_input (hz : z < N) :
    up s * C N z = profile s (z+1) z := by
  rw [up,sum_mul,sum_eq_single_of_mem z (mem_range.mpr hz),profile_source]
  exact fun i _ hi => source_other s _ hi

theorem down_input (hz : z < N) :
    down s * C N (z+1) = profile s z (z+1) := by
  rw [down,sum_mul,sum_eq_single_of_mem z (mem_range.mpr hz),profile_source]
  exact fun i _ hi => source_other s _ (by omega)

theorem up_last : up s * C N N = 0 := by
  rw [up,sum_mul]
  exact sum_eq_zero fun i hi => source_other s _ (mem_range.mp hi).ne

theorem down_first : down s * C N 0 = 0 := by
  rw [down,sum_mul]
  exact sum_eq_zero fun _ _ => source_other s _ (by omega)

theorem left_charge (u z : ℕ) :
    jz N * profile s u z = (chargeAt N u:ℂ) • profile s u z := by
  conv_lhs => rhs; rw [←profile_image]
  rw [←mul_assoc,C_charge,scalar_mul,profile_image]

theorem right_charge (u z : ℕ) :
    profile s u z * jz N = (chargeAt N z:ℂ) • profile s u z := by
  have he := congrArg star (left_charge s z u)
  have hs : star (jz N) = jz N :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (GraphCost.axial_symmetric N)
  rwa [star_mul,star_smul _ (profile s z u),profile_star,hs,Complex.star_def,
    Complex.conj_ofReal] at he

theorem up_charged : Charged (jz N) (up s) 1 := by
  change jz N * up s - up s * jz N = _
  rw [up,mul_sum,sum_mul,←sum_sub_distrib,Finset.smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [left_charge,right_charge,site_next,Complex.ofReal_add,Complex.ofReal_one]
  module

theorem down_charged : Charged (jz N) (down s) (-1) := by
  rw [←up_star]
  exact (up_charged s).adjoint (GraphCost.axial_symmetric N)

theorem up_error : Charged (jz N) (raising N-up s) 1 := by
  unfold Charged
  rw [map_sub,ProductEnergy.raising_charged,up_charged,GibbsSymmetry.scalar_sub]

theorem down_error : Charged (jz N) (star (raising N)-down s) (-1) := by
  have he := (up_error s).adjoint (GraphCost.axial_symmetric N)
  rwa [star_sub (raising N) (up s),up_star] at he
end Filter

end Pairs
end Squeezing.WeakAxis
