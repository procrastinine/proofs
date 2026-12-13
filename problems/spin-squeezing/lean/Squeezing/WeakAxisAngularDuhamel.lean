module

public import Squeezing.WeakAxisAngularShift
public import Squeezing.GraphDynamicsComparison

@[expose] public section

/-!
# Restoring the original observable and all energies in the comparison
-/

noncomputable section
namespace Squeezing.WeakAxis
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture GraphEnergy Mixed QuarticThermal
open scoped ComplexConjugate InnerProductSpace
open Complex (I)
variable {N : ℕ} {g c h t a : ℝ} {v w : Space N}

namespace Angular
open Pairs GraphSpin GraphSpin.Angle GraphEnergy.Sharp
open GibbsSymmetry (mul_scalar scalar_mul)
open GraphEnergy.Gaussian.Balance (site_next site_injective)
open GraphEnergy.Gaussian.Balance.Packet
  (C C_commute C_star C_idem C_charge P_star P_C Ladders ladders)
local notation "chargeAt" => GraphEnergy.Gaussian.Balance.site
variable {W : Mat N} {i j k l r : ℕ} {H T K : Op N} {q : ℝ}

open RotationSpectrum.Magnet (star_norm)
variable (π : Fin (r+1) ≃ Fin N)
variable {d : ℝ}

variable (s : Ladders N)
variable {u b' : ℕ}


open Pairs.Filter (weightAt weight_le weight_nn weight_zero weight_step
  window_P outside_step component_norm cutoff)
open GraphDynamics


open Pairs.Filter (window_charge profile_source up_input up_last down_input down_first
  up_charged down_charged)
open ProductEnergy (Charged)
local notation "D₁" => GraphDynamics.shifted N 1
local notation "V₀" => component Z W
local notation "win" => Pairs.Filter.window N


open Pairs.Filter (up down)
local notation "Q₀" => jz N

variable {γ : ℝ}
open Pairs.Filter (window_commute up_bound down_bound)
open GraphCost (ideal)

open Velocity (translate)
open GraphCost (ideal_symmetric ideal_charge)
open ProductEnergy (raising)
open Pairs.Filter (raising_norm)
variable {A B L : Op N} {x y z : Space N} {e f : ℝ}

def preserves (H U : Op N) :=
  U ∈ unitary (Op N) ∧ Commute H U ∧ Commute Q₀ U

theorem frame (hs : H.toLinearMap.IsSymmetric) (hq : Commute H Q₀)
    (a t : ℝ) :
    (H-ideal N a).toLinearMap.IsSymmetric ∧ Commute (H-ideal N a) (ideal N a) ∧
    preserves H (propagator (ideal N a) t) ∧
    ∀ b, preserves H (propagator (H-ideal N a) b * propagator (ideal N a) t) := by
  have hA : (H-ideal N a).toLinearMap.IsSymmetric :=
    LinearMap.IsSymmetric.sub hs (ideal_symmetric N a)
  have hb : Commute H (ideal N a) := commute_scale (hq.pow_right 2) _
  have hu := propagator_unitary (ideal_symmetric N a) t
  have hc := (propagator_commutes hb.symm t).symm
  have hz := (propagator_commutes (ideal_charge N a) t).symm
  refine ⟨hA,hb.sub_left (Commute.refl _),⟨hu,hc,hz⟩,fun b =>
    ⟨(unitary (Op N)).mul_mem (propagator_unitary hA b) hu,?_,?_⟩⟩
  · exact (propagator_commutes ((Commute.refl H).sub_left hb.symm) b).symm.mul_right hc
  exact (propagator_commutes (hq.sub_left (ideal_charge N a)) b).symm.mul_right hz

theorem shifted_action (hs : H.toLinearMap.IsSymmetric) (hq : Commute H Q₀)
    (a t : ℝ) (T : Op N) (x : Space N) :
    ‖(translate H T t - translate (ideal N a) T t) x‖ =
      ‖T (propagator (H-ideal N a) t (propagator (ideal N a) t x)) -
        propagator (H-ideal N a) t (T (propagator (ideal N a) t x))‖ := by
  obtain ⟨hA,hB,_⟩ := frame hs hq a t
  have hh := factor_action hB (ideal_symmetric N a) T t x
  rw [sub_add_cancel,sub_apply,sub_apply,show translate (H-ideal N a) T t =
    conjugate (H-ideal N a) (H-ideal N a) T t from rfl,conjugate_cancel hA] at hh
  rwa [sub_apply]

theorem cutoff_action (hs : H.toLinearMap.IsSymmetric) (hq : Commute H Q₀)
    (ht : 0 ≤ t)
    (hb : ∀ U, preserves H U → ‖(T-L) (U x)‖ ≤ e ∧ ‖ad (H-ideal N a) L (U x)‖ ≤ f) :
    ‖(translate H T t-translate (ideal N a) T t) x‖ ≤ 2*e + t*f := by
  obtain ⟨hA,_,hU,hV⟩ := frame hs hq a t
  let A := H - ideal N a
  let y := propagator (ideal N a) t x
  have hm : ‖L (propagator A t y) - propagator A t (L y)‖ ≤ t*f := by
    have hi := duhamel (x:=y) (c:=f) hA A L t (fun b => (hb _ (hV b)).2)
    rwa [abs_of_nonneg ht] at hi
  have h₁ := (hb _ (hV t)).1
  have h₂ := (hb _ hU).1
  change ‖(T-L) (propagator A t y)‖ ≤ e at h₁
  change ‖(T-L) y‖ ≤ e at h₂
  rw [sub_apply] at h₁ h₂
  have hr : ‖propagator A t (L y) - propagator A t (T y)‖ ≤ e := by
    rw [←map_sub,time_norm hA,norm_sub_rev]
    exact h₂
  rw [shifted_action hs hq]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (L (propagator A t y)) _).trans
    ((add_le_add h₁ ((norm_sub_le_norm_sub_add_norm_sub _ (propagator A t (L y)) _).trans
      (add_le_add hm hr))).trans_eq (by ring))

theorem spin_norm (ht : ladder T) : ‖T‖ ≤ N := by
  rcases ht with rfl|rfl
  · exact raising_norm _
  rw [star_norm]
  exact raising_norm _

theorem full_action (hs : H.toLinearMap.IsSymmetric) (hq : Commute H Q₀)
    (ht : 0 ≤ t) (hT : ladder T)
    (hb : ∀ U, preserves H U → ‖(T-L) (U x)‖ ≤ e ∧ ‖ad (H-ideal N a) L (U x)‖ ≤ f) :
    ‖(translate H T t-translate (ideal N a) T t) (plusX N)‖ ≤
      2*N*‖plusX N-x‖ + 2*e + t*f := by
  let D := translate H T t-translate (ideal N a) T t
  have ha : ‖D (plusX N) - D x‖ ≤ 2*N*‖plusX N-x‖ := by
    have hA := (frame hs hq a t).1
    rw [←map_sub]
    unfold D
    rw [shifted_action hs hq]
    refine (norm_sub_le _ _).trans ?_
    rw [time_norm hA]
    refine (add_le_add (T.le_opNorm _) (T.le_opNorm _)).trans ?_
    rw [time_norm hA,time_norm (ideal_symmetric N a)]
    linarith only [mul_le_mul_of_nonneg_right (spin_norm hT) (norm_nonneg (plusX N-x))]
  have hm : ‖D x‖ ≤ 2*e+t*f := cutoff_action hs hq ht hb
  change ‖D (plusX N)‖ ≤ _
  linarith only [(norm_sub_norm_le _ _).trans ha,hm]

end Angular
end Squeezing.WeakAxis
