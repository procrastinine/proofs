module

public import Squeezing.GraphEnergyRadialMoves

@[expose] public section

/-!
# A local planar spin evolves as a rotation up to field fluctuations
-/

noncomputable section
namespace Squeezing.GraphEnergy.Radial
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert
open Conjecture Exchange CollectiveTraces QuarticThermal QuarticThermal.Distance
open scoped InnerProductSpace

variable {N : ℕ} {ι : Type} [Fintype ι]

open MeanField WeightedTorque
variable {P : Mat N} {u v : ℝ} {A B : Single} {w : Space N}

def drift (P : Mat N) (u v : ℝ) (A : Single) (i : Fin N) :=
  (u:ℂ) • (site Z i * row A (P i)) - (v:ℂ) • (site A i * row Z (P i))

def principal (u : ℝ) (A : Single) (i : Fin N) :=
  (u:ℂ) • (site Z i * spinMean N A)

theorem drift_norm (h : Regular P 0) (hv : 0 ≤ v) (hj : v ≤ u) (ha : Axis A)
    (i : Fin N) : ‖drift P u v A i‖ ≤ u := by
  have he {B C : Single} (hb : Axis B) (hc : Axis C) :
      ‖site B i * row C (P i)‖ ≤ 1/2 :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (field_norm h hc i)).trans
      (hb.site_norm i))
  rw [drift]
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hv,
    abs_of_nonneg (hv.trans hj)]
  linarith only [hj,mul_le_mul_of_nonneg_left (he z_axis ha) (hv.trans hj),
    mul_le_mul_of_nonneg_left (he ha z_axis) hv]

theorem drift_sub (P : Mat N) (u v : ℝ) (A : Single) (i : Fin N) :
    drift P u v A i - principal u A i =
      (u:ℂ) • (site Z i * row A ((P-uniform N) i)) - (v:ℂ) • (site A i * row Z (P i)) := by
  rw [drift,principal,centered_row,mul_sub]
  module

theorem drift_le (hv : 0 ≤ v) (hj : v ≤ u) (ha : Axis A) (P : Mat N)
    (i : Fin N) (w : Space N) :
    ‖(drift P u v A i - principal u A i) w‖ ≤
      u * (‖row A ((P-uniform N) i) w‖ + ‖row Z (P i) w‖) := by
  rw [drift_sub,sub_apply]
  refine (norm_sub_le _ _).trans ?_
  simp only [smul_apply,mul_apply_eq_comp,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hv,abs_of_nonneg (hv.trans hj)]
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_left (site_contract z_axis _ _) (hv.trans hj))
    (mul_le_mul hj (site_contract ha _ _) (norm_nonneg _) (hv.trans hj))

theorem drift_product (h : Regular P 0) (hn : 0 < N) (hv : 0 ≤ v) (hj : v ≤ u)
    (ha : A = X ∨ A = Y) (i : Fin N) (hw : ‖w‖=1) :
    ‖(drift P u v A i * row A (P i) - principal u A i * spinMean N A) w‖ ≤
      u * (2 * fluct P w i + (N:ℝ)⁻¹) := by
  have hA : Axis A := ha.imp_right Or.inl
  have he : drift P u v A i * row A (P i) - principal u A i * spinMean N A =
      drift P u v A i * row A ((P-uniform N) i) +
      (drift P u v A i - principal u A i) * spinMean N A := by
    rw [centered_row,mul_sub,sub_mul]
    abel
  rw [he,add_apply,mul_apply_eq_comp,mul_apply_eq_comp]
  refine (norm_add_le _ _).trans ?_
  have hh := ((drift P u v A i).le_opNorm (row A ((P-uniform N) i) w)).trans
    (mul_le_mul (drift_norm h hv hj hA i) (fluct_field ha P w i) (norm_nonneg _) (hv.trans hj))
  have ht := (drift_le hv hj hA P i (spinMean N A w)).trans
    (mul_le_mul_of_nonneg_left (field_square_pass h hn ha i hw) (hv.trans hj))
  linarith only [hh,ht]

theorem mix_principal (P : Mat N) (u : ℝ) (A : Single) (i : Fin N) :
    mixRows P (principal u A) i = (u:ℂ) • (row Z (P i) * spinMean N A) := by
  simp only [mixRows,principal,row,Finset.sum_mul,GibbsSymmetry.scalar_mul,
    Finset.smul_sum,smul_smul]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_comm]

theorem mix_drift (h : Regular P 0) (hv : 0 ≤ v) (hj : v ≤ u)
    (ha : A = X ∨ A = Y) (i : Fin N) (w : Space N) :
    ‖(mixRows P (drift P u v A) i - mixRows P (principal u A) i) w‖ ≤
      u * around P w i := by
  have hA : Axis A := ha.imp_right Or.inl
  rw [mixRows,mixRows,←Finset.sum_sub_distrib,around,Finset.mul_sum,sum_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [←GibbsSymmetry.scalar_sub,smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (h.nonneg le_rfl _ _),mul_left_comm u]
  exact mul_le_mul_of_nonneg_left ((drift_le hv hj hA P j w).trans
    (mul_le_mul_of_nonneg_left (fluct_planar ha P w j) (hv.trans hj))) (h.nonneg le_rfl _ _)

theorem mixed_le (h : Regular P 0) (hn : 0 < N) (hv : 0 ≤ v) (hj : v ≤ u)
    (ha : A = X ∨ A = Y) (i : Fin N) (hw : ‖w‖=1) :
    ‖mixRows P (drift P u v A) i w‖ ≤ u * (around P w i + fluct P w i + (N:ℝ)⁻¹) := by
  have hA : Axis A := ha.imp_right Or.inl
  have hh := mix_drift h hv hj ha i w
  rw [sub_apply] at hh
  have ht := norm_sub_le (mixRows P (drift P u v A) i w - mixRows P (principal u A) i w)
    (-(mixRows P (principal u A) i w))
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at ht
  refine (ht.trans (add_le_add_left hh _)).trans ?_
  rw [mix_principal,smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (hv.trans hj),mul_apply_eq_comp]
  linarith only [mul_le_mul_of_nonneg_left (axial_pass h hn hA i hw) (hv.trans hj),
    mul_le_mul_of_nonneg_left (fluct_axial P w i) (hv.trans hj)]


end Squeezing.GraphEnergy.Radial
