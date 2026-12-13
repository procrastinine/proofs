module

public import Squeezing.WeakAxisPairsFilter
public import Squeezing.WeakAxisAngularDiagonal
public import Squeezing.GraphDynamicsBandAction

@[expose] public section

/-!
# Finite differences of the cutoff

The cutoff is constant until the shifted deficit reaches a fixed
fraction of the volume. For the interaction only differences at
distance at most two are relevant.
-/

noncomputable section
namespace Squeezing.WeakAxis
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture GraphEnergy Mixed QuarticThermal
open scoped ComplexConjugate InnerProductSpace
open Complex (I)
variable {N : ℕ} {b : ℕ} {g a h : ℝ} {v w : Space N}

namespace Pairs
open Radius (occ occ_star occ_eval occ_sq occ_nn occ_commute number number_eval number_nn move)
open GibbsSymmetry (mul_scalar scalar_mul)
variable {W : Mat N} {i j k l : Fin N} {ℓ : ℝ}


namespace Filter

open GraphDynamics
open GraphSpin (P P_commute Band)
open GraphSpin.Angle (shift shift_star shift_image shift_source shift_norm P_shift)
open GraphEnergy.Gaussian.Balance.Packet
  (C C_commute C_idem C_star C_charge P_C P_star Ladders)
open RotationSpectrum.Magnet (star_norm)
variable {p u z r : ℕ} {H K : Op N}
variable (s : Ladders N)

def outside (N l : ℕ) : ℝ := if (N:ℝ) ≤ 24*((l:ℝ)+1) then 1 else 0

theorem weight_step (hn : 0 < N) (hl : p ≤ r+2) (hk : r ≤ p+2) :
    |weightAt N p - weightAt N r| ≤ (16/(N:ℝ))*outside N p := by
  have ht : (0:ℝ) < N := by positivity
  have hl' : (p:ℝ) ≤ r+2 := by exact_mod_cast hl
  have hk' : (r:ℝ) ≤ p+2 := by exact_mod_cast hk
  unfold outside
  split
  · rw [mul_one,weightAt,weightAt]
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
    · rw [sub_self,abs_zero]; positivity
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
    · rw [sub_self,abs_zero]; positivity
    rw [sub_sub_sub_cancel_left,←sub_div,abs_div,abs_of_pos ht]
    refine div_le_div_of_nonneg_right ?_ ht.le
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · rename_i h
    have hp := Nat.cast_nonneg (α:=ℝ) p
    rw [weight_full hn (by linarith : 8*((p:ℝ)+1) ≤ N),
      weight_full hn (by linarith : 8*((r:ℝ)+1) ≤ N)]
    simp

theorem window_P (N l : ℕ) :
    window N * P N l = (weightAt N l:ℂ) • P N l :=
  ContinuousLinearMap.ext fun v => weight_P _ l v

theorem P_window (N l : ℕ) :
    P N l * window N = (weightAt N l:ℂ) • P N l :=
  ContinuousLinearMap.ext fun v => P_weight _ l v

theorem component_norm (hw : Regular W) : ‖component Z W‖ ≤ N/4 :=
  Angular.norm_of_form (component_star z_axis W) (by positivity) (Angular.axial_cap hw)

theorem block_norm (hw : Regular W) (p r : ℕ) :
    ‖P N r * component Z W * P N p‖ ≤ N/4 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [mul_apply_eq_comp,mul_apply_eq_comp]
  refine (GraphSpin.P_norm _ _ _).trans (((component Z W).le_opNorm _).trans ?_)
  exact mul_le_mul (component_norm hw) (GraphSpin.P_norm _ _ _) (norm_nonneg _) (by positivity)

theorem form (hn : 0 < N) (hw : Regular W) (hl : p ≤ r+2) (hk : r ≤ p+2) :
    ‖P N r * (component Z W * window N - window N * component Z W) * P N p‖ ≤
      4*outside N p := by
  have he : P N r * (component Z W * window N - window N * component Z W) * P N p =
      ((weightAt N p-weightAt N r:ℝ):ℂ) • (P N r * component Z W * P N p) := by
    rw [mul_sub,sub_mul,mul_assoc (P N r) (component Z W * window N),
      mul_assoc (component Z W),window_P,←mul_assoc (P N r) (window N),P_window,
      mul_scalar,mul_scalar,scalar_mul,scalar_mul,Complex.ofReal_sub]
    simp only [mul_assoc]
    module
  rw [he,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul (weight_step hn hl hk) (block_norm hw p r) (norm_nonneg _)
    ((abs_nonneg _).trans (weight_step hn hl hk))).trans_eq ?_
  field_simp
  ring

theorem outside_step (N p : ℕ) :
    (N:ℝ)^3*outside N p^2 ≤ 24^3*((p:ℝ)+1)^3 := by
  unfold outside
  split
  · rename_i h
    rw [one_pow,mul_one,←mul_pow]
    exact pow_le_pow_left₀ (by positivity) h 3
  · rw [sq,zero_mul,mul_zero]
    positivity

theorem outside_bound (v : Space N) :
    (N:ℝ)^3*‖GraphDynamics.weight N (outside N) v‖^2 ≤
      24^3*expval (shifted N 1) (shifted N 1 v) := by
  rw [norm_weight,shifted,form_weight,GraphDynamics.moment,GraphDynamics.moment,mul_sum,mul_sum]
  refine sum_le_sum fun l _ => ?_
  rw [P_weight,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  linarith only [mul_le_mul_of_nonneg_right (outside_step N l) (sq_nonneg ‖P N l v‖)]

theorem window_band (N : ℕ) : Band 0 (window N) :=
  Band.invariant (window_commute (Commute.refl (casimir N))).symm

theorem cutoff (hn : 0 < N) (hw : Regular W) (v : Space N) :
    ((N:ℝ)*‖(component Z W * window N - window N * component Z W) v‖)^2 ≤
      (20^2*24^3)*expval (shifted N 1) (shifted N 1 v)/N := by
  have hb : Band 2 (component Z W * window N - window N * component Z W) :=
    ((component_band Z W).mul (window_band N)).sub ((window_band N).mul (component_band Z W))
  have ht := band_action (w:=outside N) hb (by norm_num : (0:ℝ) ≤ 4)
    (fun _ _ h₁ h₂ => form hn hw h₂ h₁) v
  rw [le_div_iff₀ (show (0:ℝ) < N by positivity),mul_pow]
  linarith only [outside_bound v,mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) ht 2) (show 0 ≤ (N:ℝ)^3 by positivity)]

end Filter

end Pairs
end Squeezing.WeakAxis
