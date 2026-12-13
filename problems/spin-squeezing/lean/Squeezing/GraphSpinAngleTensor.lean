module

public import Squeezing.GraphEnergySharpTorque
public import Squeezing.DiffuseXXZ
public import Squeezing.ProductEnergySpin

@[expose] public section

/-!
# The traceless anisotropy is a rank-two tensor
-/

noncomputable section
namespace Squeezing.GraphSpin.Angle
variable {S q a b : ℝ} {d i j k l N : ℕ}

open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture
  GraphEnergy GraphEnergy.Sharp SpinTraces OAT Mixed
open Complex (I)
open scoped InnerProductSpace
variable {H T L R : Op N} {A B : Single} {W : Mat N}

def quad (W : Mat N) := (3:ℂ) • component Z W - V W W W

theorem double_component {c : ℂ} (hc : c*c = -1)
    (h : ∀ i : Fin N, ad H (site A i) = c • site B i)
    (g : ∀ i : Fin N, ad H (site B i) = (-c) • site A i) (W : Mat N) :
    ad H (ad H (component A W)) = (2:ℂ) • (component A W-component B W) := by
  have hh (i j : Fin N) : ad H (ad H (site A i * site A j)) =
      (2:ℂ) • (site A i * site A j - site B i * site B j) := by
    rw [ad_mul,h,h,map_add,ad_mul,ad_mul,map_smul,map_smul,h,h,g,g]
    simp only [GibbsSymmetry.mul_scalar,GibbsSymmetry.scalar_mul,smul_smul,
      mul_neg c c,hc,neg_neg]
    module
  simp only [component,map_sum,map_smul,hh,←Finset.sum_sub_distrib,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by module

theorem double_x (W : Mat N) :
    ad (jx N) (ad (jx N) (component Z W)) =
      (2:ℂ) • (component Z W - component Y W) := by
  apply double_component (c:=-I) (by rw [neg_mul_neg,Complex.I_mul_I])
  · intro i
    rw [ad_eq,(site_relations i).xz,scale_neg]
  intro i
  rw [neg_neg]
  exact (site_relations i).xy

theorem double_y (W : Mat N) :
    ad (jy N) (ad (jy N) (component Z W)) =
      (2:ℂ) • (component Z W - component X W) := by
  apply double_component Complex.I_mul_I
  · exact fun i => (site_relations i).yz
  intro i
  rw [ad_eq,(site_relations i).yx,scale_neg]

theorem axial (W : Mat N) : ad (jz N) (component Z W) = 0 :=
  ad_fixed_component (fun i => (site_relations i).zz) W

theorem fixed {A U : Op N} (h : Commute A U) : ad U A = 0 :=
  sub_eq_zero.mpr h.symm.eq

theorem eval_quad (W : Mat N) :
    ad (jx N) (ad (jx N) (quad W)) +
      ad (jy N) (ad (jy N) (quad W)) +
      ad (jz N) (ad (jz N) (quad W)) = (6:ℂ) • quad W := by
  have h := DiffuseSpin.isotropic W
  simp only [quad,map_sub,map_smul,fixed h.x,fixed h.y,fixed h.z,axial,
    map_zero,double_x,double_y,op_scale_zero]
  rw [V]
  module

end Squeezing.GraphSpin.Angle
