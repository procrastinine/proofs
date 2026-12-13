module

public import Squeezing.GraphEnergyClippedState
public import Squeezing.RadiusEnergy

@[expose] public section

/-!
# Exact physical energy in terms of the bond average

The usual XXZ Hamiltonian counts oriented pairs with coefficient one
half. The singlet cost and the axial component use the full ordered sum.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Clipped
open Finset
open scoped ComplexConjugate

variable {Γ : Type} [Fintype Γ] [AddCommGroup Γ]
open scoped Classical
variable {A : Mode Γ → ℝ} {E g μ : ℝ}
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture
open GraphSpin.Sparse (axial)
open scoped InnerProductSpace

variable {N : ℕ} {v : Space N} {i j : Fin N}

namespace Walk
variable (p : Walk Γ)


open QuarticThermal
open GraphSpin.Sparse (energy energy_apply)

theorem config_energy (q : Fin N ≃ Γ) (x : Config N) :
    energy (p.matrix q) x = volume Γ/4 - volume Γ * p.average (intensity (spins q x)) := by
  let z := spins q x
  have he (e : Γ) : (∑ i, z i * z (i+e)) = volume Γ/4 - volume Γ * bond (intensity z) e := by
    have hi (i : Γ) : (diff e z i)^2 = 1/2 - 2*(z i*z (i+e)) := by
      rw [diff,sub_sq,show (z i)^2 = _ from spins_sq q x i,
        show (z (i+e))^2 = _ from spins_sq q x _]
      ring
    have hm := mean_difference e z
    simp only [hi,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,←Finset.mul_sum] at hm
    rw [bond_pair,volume]
    linarith only [hm]
  have hc : energy (p.matrix q) x = ∑ e, p.w e * ∑ i, z i * z (i+e) := by
    simpa only [GraphSpin.Sparse.energy,spins,z,mul_assoc] using p.matrix_sum q (fun i j => axial x i * axial x j)
  rw [hc,average]
  simp only [he,mul_sub,sum_sub_distrib,←Finset.sum_mul,p.total,one_mul]
  rw [Finset.mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by unfold z; ring

theorem energy_expectation (W : Mat N) (v : Space N) :
    expval (component Z W) v = expect (law v) (energy W) := by
  rw [expval,PiLp.inner_apply,Complex.re_sum,expect]
  refine sum_congr rfl fun x _ => ?_
  change (component Z W v x * conj (v x)).re = _
  rw [energy_apply,mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    ←Complex.ofReal_mul,Complex.ofReal_re,law,mul_comm]

theorem axial_energy (q : Fin N ≃ Γ) (hv : ‖v‖ = 1) :
    expval (component Z (p.matrix q)) v =
      volume Γ/4 - volume Γ * p.average (structureFactor q v) := by
  rw [energy_expectation,show energy (p.matrix q) =
    (fun x => volume Γ/4 - volume Γ * p.average (intensity (spins q x))) from
      funext (p.config_energy q)]
  simp only [expect_sub,expect_const (law_total hv),expect_scale,average,expect_sum,
    bond,expect_div,structureFactor,spectrum]

theorem energy_identity (q : Fin N ≃ Γ) (hv : ‖v‖ = 1) (g : ℝ) :
    2*expval (Radius.H (p.matrix q) (1-g)) v =
      Radius.singletCost (p.matrix q) v - volume Γ/4 +
        g*(volume Γ/4-volume Γ*p.average (structureFactor q v)) := by
  have ht : (p.matrix q).trace = 0 := by simp [Matrix.trace,p.matrix_diag]
  rw [←p.axial_energy q hv,Radius.cost_identity (p.matrix_rows q),ht,hv,volume_eq q,
    Radius.H,GraphDynamics.xxz,one_smul,zero_sub,eval_neg,expval_rsmul,V,V,component_scale,
    form_add,form_add,form_add,form_add,expval_rsmul]
  ring


theorem zero_intensity (q : Fin N ≃ Γ) (x : Config N) :
    transform (spins q x) 0 = ∑ i, Exchange.z x i := by
  simp only [transform,AddChar.zero_apply,one_mul]
  refine Fintype.sum_equiv q.symm _ _ fun i => ?_
  cases h : x (q.symm i) <;> norm_num [spins,axial,GraphSpin.down,Exchange.z,h]

theorem zero_mode (q : Fin N ≃ Γ) (v : Space N) :
    structureFactor q v 0 = ‖jz N v‖^2/volume Γ := by
  rw [structureFactor,spectrum,expect,EuclideanSpace.norm_sq_eq,sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [intensity,zero_intensity,law,jz,diagonal_apply,norm_mul,mul_pow]
  ring

end Walk


end Squeezing.GraphEnergy.Clipped
