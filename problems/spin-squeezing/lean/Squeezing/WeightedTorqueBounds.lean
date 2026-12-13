module

public import Squeezing.WeightedTorqueUniform

@[expose] public section

/-!
# Uniform estimates for physical transverse torques

A symmetric stochastic spatial matrix with zero diagonal is split into
its constant mode and the centered matrix W. Both transverse torques of
the centered XXZ interaction admit the same estimates, with a constant
depending only on the two coupling strengths and inverse temperature.
-/

noncomputable section
namespace Squeezing.WeightedTorque

open ChainOperators GuardHilbert GraphEnergy HybridCasimir SpinTraces OAT
open GraphDynamics TowerIdentity
open Finset
open scoped InnerProductSpace

variable {N : ℕ} {W P : Mat N} {A B C : Single} {T : Op N} {a b : ℝ}

def constant (J Jz β : ℝ) := 12*|J-Jz| + curvature J Jz β (J-Jz)

theorem constant_nonneg (J Jz β : ℝ) : 0 ≤ constant J Jz β := by
  exact add_nonneg (by positivity) (curvature_nonneg _ _ _ _)

theorem bounds_pair (hn : 0 < N) (h : Regular P 0) (ha : Axis A) (hb : Axis B)
    (J Jz β r : ℝ) (hr : |r| = |J-Jz|) :
    let W := P-uniform N
    let T := (r:ℂ) • Sharp.cross A B W
    let G := ((-β:ℝ):ℂ) • xxz 0 J Jz P
    let K := constant J Jz β
    0 ≤ K ∧ ‖T‖ ≤ K*N ∧
      (∀ v : Space N, (∑ i, ‖comm T (fields W i) v‖^2) ≤ K^2*expval (D W) v) ∧
      (∀ v : Space N, |expval (comm T (comm T G)) v| ≤ K*expval (D W) v) := by
  have hw := profile hn h
  have ht := cross_bound hw ha hb r
  have hk : 4*(3*|r|) ≤ constant J Jz β := by
    rw [constant,hr]
    linarith only [curvature_nonneg J Jz β (J-Jz)]
  have hu : curvature J Jz β r ≤ constant J Jz β := by
    rw [constant,curvature,hr,curvature]
    exact le_add_of_nonneg_left (by positivity)
  refine ⟨constant_nonneg _ _ _,ht.norm.trans (mul_le_mul_of_nonneg_right
    (by linarith only [hk,abs_nonneg r]) (Nat.cast_nonneg _)),fun v => ?_,fun v => ?_⟩
  · refine (ht.field_estimate hw v).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hk 2) ?_)
    rw [expval_D hw.symm]
    exact form_nonneg _ _
  have hh := (xxz_form hn hw ha hb J Jz β r).mono hu
  rw [sub_add_cancel] at hh
  rw [expval_D hw.symm]
  exact hh.eval v

theorem bounds_x (hn : 0 < N) (h : Regular P 0) (J Jz β : ℝ) :
    let W := P-uniform N
    let T := torque (xxz 0 J Jz W) (jx N)
    let G := ((-β:ℝ):ℂ) • xxz 0 J Jz P
    let K := constant J Jz β
    0 ≤ K ∧ ‖T‖ ≤ K*N ∧
      (∀ v : Space N, (∑ i, ‖comm T (fields W i) v‖^2) ≤ K^2*expval (D W) v) ∧
      (∀ v : Space N, |expval (comm T (comm T G)) v| ≤ K*expval (D W) v) := by
  dsimp only
  rw [Sharp.torque_x]
  exact bounds_pair hn h y_axis z_axis J Jz β (Jz-J) (abs_sub_comm _ _)

theorem bounds_y (hn : 0 < N) (h : Regular P 0) (J Jz β : ℝ) :
    let W := P-uniform N
    let T := torque (xxz 0 J Jz W) (Conjecture.jy N)
    let G := ((-β:ℝ):ℂ) • xxz 0 J Jz P
    let K := constant J Jz β
    0 ≤ K ∧ ‖T‖ ≤ K*N ∧
      (∀ v : Space N, (∑ i, ‖comm T (fields W i) v‖^2) ≤ K^2*expval (D W) v) ∧
      (∀ v : Space N, |expval (comm T (comm T G)) v| ≤ K*expval (D W) v) := by
  dsimp only
  rw [Sharp.torque_y]
  exact bounds_pair hn h x_axis z_axis J Jz β (J-Jz) rfl

end Squeezing.WeightedTorque
