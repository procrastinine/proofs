module

public import Squeezing.RadiusEnergy
public import Squeezing.RadiusRotate

@[expose] public section

/-!
# Ordering the longitudinal and excitation fields in the residual torque
-/

noncomputable section
namespace Squeezing.Radius
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Conjecture Exchange CollectiveTraces QuarticThermal
open scoped InnerProductSpace

variable {N : ℕ} {A B W : Mat N} {d F K Δ : ℝ} {S : Single}

open Complex (I)

def velocity (Δ : ℝ) := (1-Δ)/2

def residual (W : Mat N) (Δ : ℝ) :=
  torque (H W Δ) (jy N) - (velocity Δ : ℂ) • jz N

theorem Mixer.velocity_pos (hb : Mixer B Δ K) : 0 < velocity Δ := by
  unfold velocity
  linarith only [hb.easy]

theorem Mixer.velocity_le (hb : Mixer B Δ K) : velocity Δ ≤ K := by
  unfold velocity
  linarith only [hb.one,(neg_le_abs _).trans hb.anisotropy]

theorem diagonal_field (A B : Mat N) :
    (∑ i, ∑ j, (B i j:ℂ) • field (cut A A i) Y j) =
      row Y (fun k => profile A B k k) := by
  simp only [field,row,cut,Matrix.of_apply,Finset.smul_sum,smul_smul]
  conv_lhs =>
    enter [2,i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp only [←scale_sum,profile_apply,Complex.ofReal_sum,Complex.ofReal_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem swap_field (hb : Mixer B Δ K) (A : Mat N) :
    pair B (count A) (field A Z) - pair B (field A Z) (count A) =
      I • row Y (fun k => profile A B k k) := by
  rw [pair,pair,← diagonal_field]
  conv_lhs =>
    enter [2]
    rw [Finset.sum_comm]
  simp only [Finset.smul_sum,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hb.symm.apply i j,← GibbsSymmetry.scalar_sub,← ad_eq,turn_z.action]
  module

theorem residual_exact (ha : Averages A d) (hb : Mixer B Δ K) :
    residual (profile A B) Δ =
      -((velocity Δ:ℂ) • (pair B (count A) (field A Z) +
        pair B (field A Z) (count A))) := by
  rw [residual,H,Sharp.torque_y,Sharp.cross,bilinear_profile,bilinear_profile,
    ha.x_eq,pair_sub_left,pair_sub_right,hb.pair_unit_left,hb.pair_unit_right,
    ha.field_sum,←site_sum,←z_halfSpin,velocity]
  push_cast
  module

theorem residual_ordered (ha : Averages A d) (hb : Mixer B Δ K) :
    residual (profile A B) Δ = -((velocity Δ:ℂ) •
      ((2:ℂ) • pair B (field A Z) (count A) + I • row Y (fun k => profile A B k k))) := by
  rw [residual_exact ha hb,←swap_field hb]
  module

theorem residual_norm (ha : Averages A d) (hb : Mixer B Δ K) (v : Space N) :
    ‖residual (profile A B) Δ v‖ ≤
      K * (2*‖pair B (field A Z) (count A) v‖ + ‖row Y (fun k => profile A B k k) v‖) := by
  rw [residual_ordered ha hb,neg_apply,smul_apply,add_apply,smul_apply,smul_apply,
    norm_neg,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb.velocity_pos]
  refine mul_le_mul hb.velocity_le ((norm_add_le _ _).trans_eq ?_) (norm_nonneg _) hb.positive.le
  rw [norm_smul,norm_smul,Complex.norm_ofNat,Complex.norm_I,one_mul]

end Squeezing.Radius
