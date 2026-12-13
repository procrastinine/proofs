module

public import Squeezing.GraphEnergyVolumeAxis

@[expose] public section

/-!
# Magnetization in a tilted spin basis

The anticommutator with a Pauli matrix recovers one Cartesian
component of the unit polarization vector. In an eigenvector of
the tilted spin this identity still holds with an insertion on
another site.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Volume
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace
open Finset

open Exchange ThermalQuench GraphDynamics GibbsSymmetry
variable {N : ℕ} {x y p β J Jz : ℝ} {A : Single} {i j : Fin N}
variable {P : Mat N}


variable {r : ℝ}

def Projection (x y : ℝ) (A : Single) (r : ℝ) :=
  ∀ {n : ℕ} (i : Fin n), localOp (axis x y) i * localOp A i +
    localOp A i * localOp (axis x y) i = ((2*r:ℝ):ℂ) • (1:Op n)

theorem projection_x (x y : ℝ) : Projection x y X x := by
  intro n i
  rw [axis_eq,add_mul,mul_add,scalar_mul,scalar_mul,mul_scalar,mul_scalar,x_axis.square,
    xy_anti]
  push_cast
  module

theorem projection_y (x y : ℝ) : Projection x y Y y := by
  intro n i
  rw [axis_eq,add_mul,mul_add,scalar_mul,scalar_mul,mul_scalar,mul_scalar,y_axis.square,
    xy_anti]
  push_cast
  module

theorem projection_z (x y : ℝ) : Projection x y Z 0 := by
  intro n i
  rw [axis_eq,add_mul,mul_add,scalar_mul,scalar_mul,mul_scalar,mul_scalar,yz_anti,zx_anti]
  push_cast
  module

theorem axis_symm (x y : ℝ) (i : Fin N) :
    (localOp (axis x y) i).toLinearMap.IsSymmetric := by
  rw [axis_eq]
  exact (scalar_symmetric (x_axis.pauli i).1 x).add (scalar_symmetric (y_axis.pauli i).1 y)

theorem Projection.insert (ha : Projection x y A r) {T : Op N} {v : Space N} {b : Bool}
    (hv : localOp (axis x y) i v = (sgn b:ℂ) • v)
    (hc : Commute (localOp (axis x y) i) T) :
    expval (localOp A i*T) v = r * sgn b * expval T v := by
  have hs (z : Space N) : ⟪v,localOp (axis x y) i z⟫_ℂ =
      ⟪localOp (axis x y) i v,z⟫_ℂ := (axis_symm x y i _ _).symm
  have he := congrArg (fun L : Op N => (⟪v,L (T v)⟫_ℂ).re) (ha i)
  have ht : localOp (axis x y) i (T v) = (sgn b:ℂ) • T v := by
    rw [←mul_apply_eq_comp,hc.eq,mul_apply_eq_comp,hv,map_smul]
  change (⟪v,(_ + _ : Op N) (T v)⟫_ℂ).re = _ at he
  rw [add_apply,mul_apply_eq_comp,mul_apply_eq_comp,inner_add_right,hs,hv,ht,map_smul,
    smul_apply,one_apply_eq_self,inner_smul_left,inner_smul_right,inner_smul_right,
    Complex.conj_ofReal,Complex.add_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul] at he
  rw [expval,expval,mul_apply_eq_comp]
  cases b <;> norm_num [sgn] at * <;> linarith only [he]

theorem Projection.single (ha : Projection x y A r) {v : Space N} {b : Bool}
    (hv : localOp (axis x y) i v = (sgn b:ℂ) • v) (hn : ‖v‖ = 1) :
    expval (localOp A i) v = r * sgn b := by
  simpa only [mul_one,eval_one,hn,one_pow] using ha.insert hv (Commute.one_right _)

end Squeezing.GraphEnergy.Volume
