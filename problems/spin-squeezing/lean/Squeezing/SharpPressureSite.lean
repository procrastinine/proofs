module

public import Squeezing.SharpPressureField

@[expose] public section

/-!
# Measuring a selected spin in the local product reference
-/

noncomputable section
namespace Squeezing.SharpPressure

open ChainOperators GuardHilbert GraphEnergy GraphEnergy.Thermal GraphEnergy.MeanField
open HybridCasimir HybridGibbs Mixed SpinTraces OAT ThermalQuench Exchange
open ProductEnergy NormedSpace
open scoped InnerProductSpace

variable {N : ℕ} {σ : Op N} {A B : Single} {u v : Space N} {i : Fin N} {s : Bool} {z : ℝ}

theorem reverse {A B : Single} (h : Anticommute A B) : Anticommute B A := by
  intro n i
  rw [h,neg_neg]

theorem zero_entry (ha : Axis A) (h : Anticommute A B)
    (hu : localOp A i u = (sgn s:ℂ) • u) (hv : localOp A i v = (sgn s:ℂ) • v) :
    ⟪u,localOp B i v⟫_ℂ = 0 := by
  have he : localOp A i (localOp B i v) = -localOp B i (localOp A i v) :=
    DFunLike.congr_fun (reverse h i) v
  have hh : ⟪localOp A i u,localOp B i v⟫_ℂ =
      ⟪u,localOp A i (localOp B i v)⟫_ℂ := (ha.pauli i).1 _ _
  rw [hu,he,hv,map_smul,inner_smul_left,inner_neg_right,inner_smul_right,
    Complex.conj_ofReal] at hh
  cases s <;> norm_num [sgn] at hh
  · exact neg_eq_self.mp hh
  exact neg_eq_self.mp hh.symm

theorem aligned_entry (σ : Op N) (ha : Axis A)
    (hu : localOp A i u = (sgn s:ℂ) • u) (hv : localOp A i v = (sgn s:ℂ) • v) :
    ⟪u,aligned σ i v⟫_ℂ = ((mag σ A i*sgn s:ℝ):ℂ) * ⟪u,v⟫_ℂ := by
  simp only [aligned,atSite,add_apply,smul_apply,inner_add_right,inner_smul_right,
    Complex.ofReal_mul]
  rcases ha with rfl | rfl | rfl
  · rw [zero_entry x_axis xy_anti hu hv,zero_entry x_axis (reverse zx_anti) hu hv,hv,
      inner_smul_right]
    ring
  · rw [zero_entry y_axis (reverse xy_anti) hu hv,zero_entry y_axis yz_anti hu hv,hv,
      inner_smul_right]
    ring
  rw [zero_entry z_axis zx_anti hu hv,zero_entry z_axis (reverse yz_anti) hu hv,hv,
    inner_smul_right]
  ring

theorem mag_radius (σ : Op N) (ha : Axis A) (i : Fin N) : (mag σ A i)^2 ≤ radius σ i^2 := by
  rw [radius_sq,magSq]
  rcases ha with rfl | rfl | rfl <;>
    linarith only [sq_nonneg (mag σ X i),sq_nonneg (mag σ Y i),sq_nonneg (mag σ Z i)]

theorem response {r m : ℝ} (hz : z ∈ Set.Ico (0:ℝ) 1) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (hm : m^2 ≤ r^2) (s : Bool) :
    Real.cosh (field z r*r) + Real.sinh (field z r*r)/r * (m*sgn s) =
      Real.exp (sitePressure (field z r) r) * coin ((1+z*m)/2) s := by
  have hp : 0 < 2*Real.cosh (field z r*r) :=
    mul_pos (by norm_num) (Real.cosh_pos _)
  rw [sitePressure,Real.exp_log hp]
  have he : Real.sinh (field z r*r)/r * m = z * Real.cosh (field z r*r)*m := by
    rcases hr.1.eq_or_lt with h|h
    · have h₀ : m=0 := by nlinarith only [hm,h]
      rw [h₀,mul_zero,mul_zero]
    have hu := field_eq hz hr
    rw [Real.tanh_eq_sinh_div_cosh,div_eq_iff (Real.cosh_pos _).ne'] at hu
    rw [hu]
    field_simp
  rw [←mul_assoc _ m,he]
  cases s <;> norm_num [coin,sgn] <;> ring

theorem tilted_entry (d : Density σ) (hz : z ∈ Set.Ico (0:ℝ) 1) (ha : Axis A)
    (hu : localOp A i u = (sgn s:ℂ) • u) (hv : localOp A i v = (sgn s:ℂ) • v) :
    ⟪u,exp ((field z (radius σ i):ℂ) • aligned σ i) v⟫_ℂ =
      ((Real.exp (sitePressure (field z (radius σ i)) (radius σ i)) *
        coin ((1+z*mag σ A i)/2) s:ℝ):ℂ) * ⟪u,v⟫_ℂ := by
  have hs : (aligned σ i).toLinearMap.IsSymmetric := site_symm _ _ _ _
  rw [exp_line hs (aligned_square _ _) _,add_apply,smul_apply,smul_apply,one_apply_eq_self,
    inner_add_right,inner_smul_right,inner_smul_right,aligned_entry σ ha hu hv,
    ←response hz (radius_bounds d i) (mag_radius σ ha i) s,Complex.ofReal_add,
    Complex.ofReal_mul (Real.sinh _ / _),add_mul,mul_assoc]

end Squeezing.SharpPressure
