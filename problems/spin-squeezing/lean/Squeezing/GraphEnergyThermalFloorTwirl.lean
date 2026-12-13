module

public import Squeezing.GraphEnergyThermalFloor
public import Squeezing.GraphEnergyRadialShortLimits
public import Squeezing.GraphEnergyGaussianBalanceSpinLength
public import Squeezing.GraphEnergyGaussianSeedHalfTurn
public import Squeezing.ChargeLimitAlignment
public import Squeezing.WeightedLab

@[expose] public section

/-!
# Preserving every charge block through a change of orientation
-/

noncomputable section
namespace Squeezing.GraphEnergy.ThermalFloor
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT Ward GraphDynamics GibbsSymmetry
open Exchange FieldRotation Filter
open scoped InnerProductSpace Topology
open Gaussian (step step_pos step_sq step_normal)
open Radial (shortProj band cutoff shortCost shortCap shortCost_pos shortCap_one)
variable {N : ℕ} {σ A B H : Op N} {P : Mat N} {K c q u v J Jz β τ C : ℝ}


theorem invariant_rotation (h : Commute (jz N) A) (t : ℝ) :
    Commute (rot t) A := by
  have he (f : Config N → ℂ) (x y : Config N) :
      element (A*diagonal f) x y = f y * element A x y := by
    rw [element_apply,mul_apply_eq_comp,diagonal_basis,map_smul,element_apply]
    rfl
  apply element_ext
  intro x y
  have hh := congrArg (fun B => element B x y) h.eq
  simp only [jz,diagonal_element,he] at hh
  rw [rot,diagonal_element,he]
  by_cases he' : element A x y = 0
  · rw [he',mul_zero,mul_zero]
  rw [FieldRotation.phase,FieldRotation.phase,mul_right_cancel₀ he' hh]

theorem charge_zero (P : Mat N) (β J Jz : ℝ) :
    mean (base (xxz 0 J Jz P) β) (jz N) = 0 := by
  have hf : Commute (DiffuseSpin.reflect N) (xxz 0 J Jz P) :=
    ContinuousLinearMap.ext (WeightedTorque.reflect P J Jz)
  have hv := root_commutes hf.symm β
  have hb : Commute (base (xxz 0 J Jz P) β) (DiffuseSpin.reflect N) := hv.mul_left hv
  let r := Seed.HalfTurn.physical N
  exact r.odd hb.symm r.z

theorem orient (d : Density σ) (h : H.toLinearMap.IsSymmetric)
    (hw : ∀ A, Commute (jz N) A → mean σ A = gibbs H A β) (hq : Witness σ q) :
    ∃ η : Op N, Density η ∧ mean η (jy N) = 0 ∧
      (∀ A, Commute (jz N) A → mean η A = mean (base H β) A) ∧ Witness η q := by
  obtain ⟨t,ht⟩ := ChargeLimit.align_y σ
  have hu := ChargeLimit.turn N t
  refine ⟨evolve (rot t) σ,⟨after_positive d.positive _,after_trace d.trace hu⟩,
    ht,?_,ChargeLimit.turn_witness hq t⟩
  intro A ha
  rw [base_mean h,ChargeLimit.mean_dual,mul_assoc,(invariant_rotation ha t).symm.eq,
    ←mul_assoc,(Unitary.mem_iff.mp hu).1,one_mul,hw _ ha]

end Squeezing.GraphEnergy.ThermalFloor
