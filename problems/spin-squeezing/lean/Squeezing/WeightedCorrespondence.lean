module

public import Squeezing.WeightedThermalWindow

@[expose] public section

/-!
# Thermal order and the product at the same finite energy
-/

noncomputable section
namespace Squeezing.WeightedTorque
open ChainOperators Conjecture GuardHilbert HybridGibbs Mixed MixedNoise
open GraphEnergy GraphEnergy.Thermal GraphEnergy.MeanField ProductEnergy
open Velocity Velocity.Pointer TowerIdentity
open Ward hiding ad
open scoped InnerProductSpace
variable {N : ℕ} {σ L R A B G T : Op N} {x s t b z C K : ℝ}

open Layer.Thermal GraphDynamics
open GraphEnergy.Sharp (strength limit rate)
variable {P : Mat N} {J Jz β c m M : ℝ}
open DiffuseSpin (output product_density system_charge system_reflection iso_rot ferro_system)
open ProductCost (Action Transfer)
open Filter OAT CubicTime
open scoped Topology
variable {n : ℕ → ℕ} {T : ∀ i, Mat (n i+2)} {p r : ℝ}
open GraphEnergy.Sharp (initialRate)
open Polarization (Squeezes scaledInput boundaryTime Protocol Regime LogBound duration)
variable {u A F : ℝ} {b : ℕ → ℝ}
open Polarization (Tenth Score GainBound fifth)
open GraphCost (times best particles_top)
variable {γ t : ℕ → ℝ} {δ : ℝ}
open DiffuseSpin (Exact prepare experiment excess resolution)
open Polarization (boundary_pos boundary_sq fifth_top fifth_one fifth_two fifth_pow)
variable {M : ℕ → ℝ}

theorem distance_fixed (hn : Tendsto n atTop atTop) (J β : ℝ) :
    Tendsto (fun k => criticalDistance (n k) J β) atTop atTop ↔ 4 < β*J := by
  constructor
  · intro h
    by_contra! hh
    obtain ⟨k,hk⟩ := (h.eventually (eventually_gt_atTop 0)).exists
    rw [criticalDistance,max_eq_left (sub_nonpos.mpr hh),mul_zero] at hk
    exact hk.false
  exact fun h => (boundary_grows hn).atTop_mul_pos
    (lt_max_of_lt_right (sub_pos.mpr h) : 0 < max 0 (β*J-4)) tendsto_const_nhds

theorem correspondence {f : Conjecture.Family} (hN : f.sites = fun k => n k+2)
    (g : Diffuse T c) (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J)
    (hH : ∀ k, HEq (f.H k) (xxz 0 J Jz (T k)))
    (hf : Precision T (1/10)) (hβ : 0 < β) (hC : 0 < C) :
    let ρ := fun k => experiment (T k) J Jz β
    (ordered f β ↔ Squeezes (n:=n) ρ (fun k => C*Real.sqrt (particles (n k)))) ∧
    (ordered f β ↔ Squeezes (n:=n) ρ (fun k => C*boundaryTime (n k))) := by
  have ho : ordered f β ↔ 4 < β*J := by
    cases f with
    | mk sites growing H h =>
      change sites = _ at hN
      subst sites
      exact g.ordered_iff (fun k => eq_of_heq (hH k)) hc hβ hz hj
  have ht := ho.trans (distance_fixed (grows g) J β).symm
  obtain ⟨h₁,h₂⟩ := thermal_decision g hc hz hj hβ tendsto_const_nhds hf hC
  exact ⟨ht.trans h₁.symm,ht.trans h₂.symm⟩

open GraphEnergy.Torus
variable {d : ℕ} {α : ℝ}

theorem powers_thermal (hd : 0 < d) (ha : 0 ≤ α) (hh : α < 11*d/20)
    (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β) (hγ : Tendsto γ atTop (𝓝 β))
    (hC : 0 < C) :
    let ρ := fun k => experiment (Torus.profile (label hd k) α) J Jz (γ k)
    let target := Tendsto (fun k => criticalDistance (extra d k) J (γ k)) atTop atTop
    (Squeezes (n:=extra d) ρ (fun k => C*Real.sqrt (particles (extra d k))) ↔ target) ∧
    (Squeezes (n:=extra d) ρ (fun k => C*boundaryTime (extra d k)) ↔ target) := by
  have hv : α < d := by linarith only [hh,ha]
  exact thermal_decision (diffuse (label hd) (extra_top hd) hd ha hv)
    (gap_pos hd hv) hz hj hβ hγ (powers_precision hd ha hh) hC

theorem powers_correspondence (hd : 0 < d) (ha : 0 ≤ α) (hh : α < 11*d/20)
    (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β) (hC : 0 < C) :
    let ρ := fun k => experiment (Torus.profile (label hd k) α) J Jz β
    let order := ordered (series hd α J Jz) β
    (order ↔ Squeezes (n:=extra d) ρ (fun k => C*Real.sqrt (particles (extra d k)))) ∧
    (order ↔ Squeezes (n:=extra d) ρ (fun k => C*boundaryTime (extra d k))) := by
  have hv : α < d := by linarith only [hh,ha]
  exact correspondence (f:=series hd α J Jz) rfl
    (diffuse (label hd) (extra_top hd) hd ha hv) (gap_pos hd hv)
    hz hj (fun _ => HEq.rfl) (powers_precision hd ha hh) hβ hC

end Squeezing.WeightedTorque
