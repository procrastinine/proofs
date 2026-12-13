module

public import Squeezing.GraphSpinQuenchGlobal
public import Squeezing.RadiusLift
public import Squeezing.GraphEnergyMeanMoments

@[expose] public section

/-!
# First spin derivatives on the fully polarized input
-/

noncomputable section
namespace Squeezing.GraphSpin.Quench
open ChainOperators GuardHilbert GraphEnergy HybridCasimir SpinTraces OAT
  GraphDynamics Conjecture GibbsSymmetry
open scoped InnerProductSpace
open Finset
open Complex (I)
open Sharp (bilinear)
open WeightedTorque (spin_total)

variable {N : ℕ} {T U D : Mat N} {A B : Single} {i j k : Fin N}

open Radius (ket_up)
open HybridProduct

theorem x_up (i : Fin N) : site X i (plusX N) = (1/2:ℂ) • plusX N := by
  rw [←ket_up,site,smul_apply,MeanField.x_ket]
  simp [ThermalQuench.sgn]

theorem z_up (i : Fin N) : site Z i (plusX N) = I • site Y i (plusX N) := by
  have he : site X i * site Y i - site Y i * site X i = I • site Z i := by
    rw [←ad_eq,←WeightedTorque.bracket,local_bracket,←x_halfSpin]
    exact (site_relations i).xy
  have hh := congrArg (fun A : Op N => A (plusX N)) he
  simp only [Sharp.site_anti xy_anti,sub_apply,neg_apply,mul_apply_eq_comp,x_up,
    map_smul,smul_apply] at hh
  have hc : I • (I • site Z i (plusX N)) = -site Z i (plusX N) := by
    rw [smul_smul,Complex.I_mul_I,neg_one_smul]
  rw [←hh] at hc
  rw [←neg_neg (site Z i (plusX N)),←hc]
  module

theorem spin_square (h : Axis A) (i : Fin N) (v : Space N) :
    site A i (site A i v) = (1/4:ℂ) • v := by
  rw [←mul_apply_eq_comp,h.site_square,smul_apply,one_apply_eq_self]

theorem zy_up (i : Fin N) :
    site Z i (site Y i (plusX N)) = (-(I/4):ℂ) • plusX N := by
  rw [←mul_apply_eq_comp,←neg_neg (site Z i * site Y i),←Sharp.site_anti yz_anti,
    neg_apply,mul_apply_eq_comp,z_up,map_smul,spin_square y_axis]
  module

theorem off_up (A : Single) (h : i ≠ j) :
    site A i (site Y j (plusX N)) = site Y j (site A i (plusX N)) := by
  rw [←mul_apply_eq_comp,(sites_commute A Y h).eq,mul_apply_eq_comp]

def degree (T : Mat N) (i : Fin N) : ℝ := ∑ j, T i j

theorem row_x (T : Mat N) (i : Fin N) :
    row X (T i) (plusX N) = ((degree T i:ℂ)/2) • plusX N := by
  simp only [degree,row,sum_apply,smul_apply,x_up,smul_smul,Complex.ofReal_sum,←sum_smul,
    ←sum_mul]
  module

theorem row_z (T : Mat N) (i : Fin N) :
    row Z (T i) (plusX N) = I • row Y (T i) (plusX N) := by
  simp only [row,sum_apply,smul_apply,z_up,smul_sum]
  exact sum_congr rfl fun j _ => by module

theorem row_off_up (ht : T i i = 0) (A : Single) :
    site A i (row Y (T i) (plusX N)) = row Y (T i) (site A i (plusX N)) := by
  simp only [row,sum_apply,smul_apply,map_sum,map_smul]
  refine sum_congr rfl fun j _ => ?_
  by_cases he : i=j
  · subst j
    rw [ht,Complex.ofReal_zero,zero_smul,zero_smul]
  rw [off_up A he]

theorem row_diff (T U : Mat N) (A : Single) (i : Fin N) :
    row A ((T-U) i) = row A (T i) - row A (U i) := by
  simp only [row,Matrix.sub_apply,Complex.ofReal_sub,←sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by module

namespace Bonds
variable (h : Bonds T U)
include h

theorem site_x_up (j : Fin N) :
    flow T U (site X j) (plusX N) =
      (-I) • site Y j (row Y ((T-U) j) (plusX N)) := by
  rw [h.local_x,sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,row_z,
    row_off_up (h.noX j),z_up,map_smul,map_smul,row_diff,sub_apply,map_sub,
    ←row_off_up (h.noX j)]
  module

theorem site_z_up (i : Fin N) :
    flow T U (site Z i) (plusX N) =
      (1/2:ℂ) • (row Y (T i) (plusX N) - (degree T i:ℂ) • site Y i (plusX N)) := by
  rw [h.local_z,sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,row_x,
    row_off_up (h.noX i),x_up,map_smul,map_smul]
  module

theorem slope_y :
    flow T U (jy N) (plusX N) = (1/2:ℂ) • row Z (degree (T-U)) (plusX N) := by
  rw [h.collective_y,←row_sum,sum_apply,row,sum_apply,smul_sum]
  exact sum_congr rfl fun i _ => by rw [mul_apply_eq_comp,row_x,map_smul,smul_apply]; module

theorem slope_x :
    flow T U (jx N) (plusX N) = (-I) • component Y (T-U) (plusX N) := by
  rw [x_halfSpin,spin_total,map_sum,sum_apply]
  change _ = (-I) • bilinear Y Y (T-U) (plusX N)
  rw [←row_sum,sum_apply,smul_sum]
  exact sum_congr rfl fun i _ => by rw [h.site_x_up,mul_apply_eq_comp]

end Bonds

end Squeezing.GraphSpin.Quench
