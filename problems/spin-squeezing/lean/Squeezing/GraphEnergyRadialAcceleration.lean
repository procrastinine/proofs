module

public import Squeezing.GraphEnergyRadialGlobal

@[expose] public section

/-!
# The iterated commutator of the generator with one axial spin
-/

noncomputable section
namespace Squeezing.GraphEnergy.Radial
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert
open Conjecture Exchange CollectiveTraces QuarticThermal QuarticThermal.Distance
open scoped InnerProductSpace

variable {N : ℕ} {ι : Type} [Fintype ι]

open MeanField WeightedTorque
variable {P : Mat N} {u v : ℝ} {A B : Single} {w : Space N}

open Complex (I)

theorem mix_scaled (P : Mat N) (F : Fin N → Op N) (a : ℂ) (i : Fin N) :
    mixRows P (fun j => a • F j) i = a • mixRows P F i := by
  simp only [mixRows,Finset.smul_sum,smul_smul]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_comm]

theorem x_drift (h : Regular P 0) (u v : ℝ) (i : Fin N) :
    ad (coupling P u v) (site X i) = (-(2*I)) • drift P u v Y i := by
  rw [spin_x h,drift]
  module

theorem y_drift (h : Regular P 0) (u v : ℝ) (i : Fin N) :
    ad (coupling P u v) (site Y i) = (2*I) • drift P u v X i :=
  spin_y h u v i

theorem x_field (h : Regular P 0) (u v : ℝ) (i : Fin N) :
    ad (coupling P u v) (row X (P i)) = (-(2*I)) • mixRows P (drift P u v Y) i := by
  simp only [ad_row,x_drift h,mix_scaled]

theorem y_field (h : Regular P 0) (u v : ℝ) (i : Fin N) :
    ad (coupling P u v) (row Y (P i)) = (2*I) • mixRows P (drift P u v X) i := by
  simp only [ad_row,y_drift h,mix_scaled]

def curvature (P : Mat N) (u v : ℝ) (A : Single) (i : Fin N) : Op N :=
  drift P u v A i * row A (P i) - site A i * mixRows P (drift P u v A) i

theorem current_drift (h : Regular P 0) (u v : ℝ) (i : Fin N) :
    ad (coupling P u v) (current P i) =
      (-(2*I)) • (curvature P u v X i + curvature P u v Y i) := by
  rw [current,map_sub,ad_mul,ad_mul,x_drift h,y_drift h,x_field h,y_field h,
    GibbsSymmetry.scalar_mul,GibbsSymmetry.scalar_mul,GibbsSymmetry.mul_scalar,
    GibbsSymmetry.mul_scalar,curvature,curvature]
  module

theorem iterated (h : Regular P 0) (u v : ℝ) (i : Fin N) :
    ad (coupling P u v) (ad (coupling P u v) (site Z i)) =
      ((4*u:ℝ):ℂ) • (curvature P u v X i + curvature P u v Y i) := by
  rw [spin_z h,map_smul,current_drift h,smul_smul]
  congr 1
  push_cast
  linear_combination -4 * (u:ℂ) * Complex.I_mul_I

theorem curvature_le (h : Regular P 0) (hn : 0 < N) (hv : 0 ≤ v) (hj : v ≤ u)
    (ha : A = X ∨ A = Y) (i : Fin N) (hw : ‖w‖=1) :
    ‖(curvature P u v A i - principal u A i * spinMean N A) w‖ ≤
      u * (3*fluct P w i + around P w i + 2*(N:ℝ)⁻¹) := by
  have hA : Axis A := ha.imp_right Or.inl
  rw [curvature,sub_right_comm,sub_apply]
  refine (norm_sub_le _ _).trans ?_
  have ht := (site_contract hA i _).trans (mixed_le h hn hv hj ha i hw)
  rw [mul_apply_eq_comp]
  linarith only [drift_product h hn hv hj ha i hw,ht]

theorem combined_le (h : Regular P 0) (hn : 0 < N) (hv : 0 ≤ v) (hj : v ≤ u)
    (i : Fin N) (hw : ‖w‖=1) :
    ‖(curvature P u v X i + curvature P u v Y i - site Z i * energyDensity P u v) w‖ ≤
      6*u * spread P w i := by
  have hd := site_density_le P hv hj i w
  rw [←two_principals] at hd
  let R := fun A => curvature P u v A i - principal u A i * spinMean N A
  have he : curvature P u v X i + curvature P u v Y i - site Z i * energyDensity P u v =
      (R X + R Y) + ((principal u X i * spinMean N X + principal u Y i * spinMean N Y) -
        site Z i * energyDensity P u v) := by unfold R; abel
  rw [he,add_apply]
  refine (norm_add_le _ _).trans ?_
  rw [add_apply]
  refine (add_le_add (norm_add_le _ _) hd).trans ?_
  unfold R spread
  linarith only [curvature_le h hn hv hj (Or.inl rfl : X = X ∨ X = Y) i hw,
    curvature_le h hn hv hj (Or.inr rfl : Y = X ∨ Y = Y) i hw,
    mul_nonneg (hv.trans hj) (around_nn h w i),mul_nonneg (hv.trans hj) (overall_nn P w),
    mul_nonneg (hv.trans hj) (show 0 ≤ (N:ℝ)⁻¹ by positivity)]


end Squeezing.GraphEnergy.Radial
