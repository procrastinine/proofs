module

public import Squeezing.GraphEnergySharpQuadratic
public import Squeezing.GraphDynamicsXXZ
public import Squeezing.ProductEnergyPartition
public import Squeezing.GraphEnergyMeanGibbs

@[expose] public section

/-!
# The physical torques as symmetric mixed spin interactions

After splitting off the collective Hamiltonian, the nonuniform torque
is a mixed component with exactly the centered spatial profile. The two
transverse directions have opposite signs.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Sharp
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

open GraphDynamics
open Complex (I)

variable {N : ℕ} {A B : Single} {H : Op N} {c : ℂ}

theorem xxz_split (J Jz : ℝ) (P : Mat N) :
    xxz 0 J Jz P = ProductEnergy.reference N J (J-Jz) + xxz 0 J Jz (P-uniform N) := by
  have he := model_eq (0:Op N) J Jz P
  rw [model,generator,deficit,GraphCost.ideal,offset,residual,residual] at he
  rw [ProductEnergy.reference,ProductEnergy.exchange,GraphCost.ideal,
    show -J/(2*N) = -(J/2)*(N:ℝ)⁻¹ by ring]
  rw [eq_sub_of_add_eq he.symm]
  unfold xxz
  push_cast
  module

theorem ad_component (h : ∀ i : Fin N, ad H (site A i) = c • site B i) (T : Mat N) :
    ad H (component A T) = c • (bilinear B A T + bilinear A B T) := by
  simp only [component,bilinear,map_sum,map_smul,ad_mul,h,
    GibbsSymmetry.scalar_mul,GibbsSymmetry.mul_scalar,←Finset.sum_add_distrib,
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by module

theorem ad_fixed_component (h : ∀ i : Fin N, ad H (site A i) = 0) (T : Mat N) :
    ad H (component A T) = 0 := by
  simp only [component,map_sum,map_smul,ad_mul,h,zero_mul,mul_zero,add_zero,
    op_scale_zero,Finset.sum_const_zero]

theorem torque_x (J Jz : ℝ) (W : Mat N) :
    torque (xxz 0 J Jz W) (jx N) = ((Jz-J:ℝ):ℂ) • cross Y Z W := by
  have hx (i : Fin N) : ad (jx N) (site X i) = 0 := (site_relations i).xx
  have hy (i : Fin N) : ad (jx N) (site Y i) = I • site Z i := (site_relations i).xy
  have hz (i : Fin N) : ad (jx N) (site Z i) = (-I) • site Y i := by
    rw [ad_eq,(site_relations i).xz,scale_neg]
  have he : ad (jx N) (xxz 0 J Jz W) = I • (((Jz-J:ℝ):ℂ) • cross Y Z W) := by
    rw [xxz,V,map_sub,map_zero,map_smul,map_add,map_add,ad_fixed_component hx,
      component_scale Y,component_scale Z,map_smul,map_smul,ad_component hy,ad_component hz,
      cross]
    push_cast
    module
  change I • (xxz 0 J Jz W * jx N - jx N * xxz 0 J Jz W) = _
  rw [←neg_sub,←ad_eq,he]
  rw [show ∀ T : Op N, I • -(I • T) = T by
    intro T
    rw [smul_neg,smul_smul,Complex.I_mul_I,scale_neg,neg_neg]
    module]

theorem torque_y (J Jz : ℝ) (W : Mat N) :
    torque (xxz 0 J Jz W) (jy N) = ((J-Jz:ℝ):ℂ) • cross X Z W := by
  have hx (i : Fin N) : ad (jy N) (site X i) = (-I) • site Z i := by
    rw [ad_eq,(site_relations i).yx,scale_neg]
  have hy (i : Fin N) : ad (jy N) (site Y i) = 0 := (site_relations i).yy
  have hz (i : Fin N) : ad (jy N) (site Z i) = I • site X i := (site_relations i).yz
  have he : ad (jy N) (xxz 0 J Jz W) = I • (((J-Jz:ℝ):ℂ) • cross X Z W) := by
    rw [xxz,V,map_sub,map_zero,map_smul,map_add,map_add,ad_fixed_component hy,
      component_scale X,component_scale Z,map_smul,map_smul,ad_component hx,ad_component hz,
      cross]
    push_cast
    module
  change I • (xxz 0 J Jz W * jy N - jy N * xxz 0 J Jz W) = _
  rw [←neg_sub,←ad_eq,he]
  rw [show ∀ T : Op N, I • -(I • T) = T by
    intro T
    rw [smul_neg,smul_smul,Complex.I_mul_I,scale_neg,neg_neg]
    module]

end Squeezing.GraphEnergy.Sharp
