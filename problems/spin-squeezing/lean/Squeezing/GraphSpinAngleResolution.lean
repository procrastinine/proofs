module

public import Squeezing.GraphEnergyGaussianBalancePacketBlocks
public import Squeezing.ProductEnergyCharge

@[expose] public section

/-!
# Summing the squared detector error over input charges
-/

noncomputable section
namespace Squeezing.GraphSpin.Angle
variable {S q a b : ℝ} {d i j k l N : ℕ}

open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture
  GraphEnergy GraphEnergy.Sharp SpinTraces OAT Mixed
open Complex (I)
open scoped InnerProductSpace
variable {H T L R : Op N} {A B : Single} {W : Mat N}

open ProductEnergy (raising)
open GibbsSymmetry
open GraphEnergy.Gaussian.Balance (site_next site_injective)
open GraphEnergy.Gaussian.Balance.Packet (C C_star C_idem C_charge P_star P_C D edge Ladders)
local notation "chargeAt" => GraphEnergy.Gaussian.Balance.site
variable (s : Ladders N)

open GraphEnergy.Gaussian.Balance (spin_lattice slice_level)
open GraphEnergy.Gaussian.Balance.Packet (C_commute C_slice)
open GraphEnergy.Gaussian (system)
open Finset

theorem charge_sum (y : Space N) : ∑ j ∈ range (N+1), C N j y = y := by
  let f := (system 0 0 (0 : Mat N)).frame
  have he : ∑ j ∈ range (N+1), C N j = 1 := by
    apply Velocity.on_basis f.B
    intro i
    simp only [sum_apply,C_slice f rfl,slice_level,one_apply_eq_self]
    obtain ⟨j,hj,hi⟩ := spin_lattice f rfl i
    rw [sum_eq_single_of_mem j hj,ite_eq_left hi]
    intro k _ hk
    rw [ite_eq_right (fun h => hk (site_injective N (h.symm.trans hi)))]
  rw [←sum_apply,he,one_apply_eq_self]

theorem neutral_sum (h : Commute (jz N) (star T*T)) (y : Space N) :
    ∑ j ∈ range (N+1), ‖T (C N j y)‖^2 = ‖T y‖^2 := by
  have he (j : ℕ) : ‖T (C N j y)‖^2 = (⟪C N j y,(star T*T) y⟫_ℂ).re := by
    have hf : C N j (C N j y) = C N j y := DFunLike.congr_fun (C_idem N j) y
    have hs : (C N j).toLinearMap.IsSymmetric :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (C_star N j)
    have hc : (star T*T) (C N j y) = C N j ((star T*T) y) :=
      DFunLike.congr_fun (C_commute j h).symm.eq y
    conv_rhs => rw [←hf,hs.apply_clm,←hc,mul_apply_eq_comp,
      ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,Ward.norm_square]
  simp_rw [he]
  rw [←Complex.re_sum,←sum_inner,charge_sum,mul_apply_eq_comp,
    ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,Ward.norm_square]

theorem charge_parseval (y : Space N) :
    ∑ j ∈ range (N+1), ‖C N j y‖^2 = ‖y‖^2 := by
  have he : Commute (jz N) (star (1:Op N)*1) := by
    rw [star_one,mul_one]
    exact Commute.one_right _
  simpa only [one_apply_eq_self] using neutral_sum he y

theorem charge_moment (y : Space N) :
    ∑ j ∈ range (N+1), chargeAt N j^2 * ‖C N j y‖^2 = ‖jz N y‖^2 := by
  have hs : star (jz N) = jz N :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (GraphCost.axial_symmetric N)
  have he : Commute (jz N) (star (jz N)*jz N) := by
    rw [hs]
    exact (Commute.refl _).mul_right (Commute.refl _)
  rw [←neutral_sum he]
  apply sum_congr rfl
  intro i _
  rw [←mul_apply_eq_comp,C_charge,smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs]

end Squeezing.GraphSpin.Angle
