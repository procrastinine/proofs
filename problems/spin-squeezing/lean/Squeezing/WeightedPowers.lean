module

public import Squeezing.WeightedSharp
public import Squeezing.DiffuseExact

@[expose] public section

/-!
# Mixed states on periodic power-law magnets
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

open GraphEnergy.Torus
variable {d : ℕ} {α : ℝ}

theorem rate_power {L : ℕ → ℕ} [∀ k, NeZero (L k)]
    (e : ∀ k, Fin (n k+2) ≃ Point d (L k))
    (hn : Tendsto n atTop atTop) (hd : 0 < d) (ha : 0 ≤ α)
    (hr : 0 < r) (hh : 2*α < d*(1+r)) :
    Tendsto (fun k => rate (Torus.profile (e k) α)/(particles (n k))^r) atTop (𝓝 0) := by
  obtain ⟨w,hw,hw',ht⟩ := inner_exponent hd hr hh
  have hn' := GraphCost.particles_top hn
  have hf : Tendsto (fun k => frob (Torus.profile (e k) α)/(particles (n k))^r) atTop (𝓝 0) := by
    have hb := (tendsto_const_nhds (x:=Torus.envelope d α (d*(1+w)))).div_atTop
      ((tendsto_rpow_atTop (sub_pos.mpr hw')).comp hn')
    refine squeeze_zero (fun k => div_nonneg (frob_nonneg _) (Real.rpow_nonneg
      (size_pos _).le _)) (fun k => ?_) hb
    have hx := frob_power (e k) hd (side_two (e k)) ha hw ht
    rw [Nat.cast_add,Nat.cast_ofNat] at hx
    refine (div_le_div_of_nonneg_right hx (Real.rpow_nonneg (size_pos (n k)).le r)).trans_eq ?_
    change _ * particles (n k)^w/_ = _ / particles (n k) ^ (r-w)
    rw [Real.rpow_sub (size_pos _),div_div_eq_mul_div]
  have hl := (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero.comp hn'
  have hc := (tendsto_const_nhds (x:=(1+Real.log 2))).div_atTop ((tendsto_rpow_atTop hr).comp hn')
  have hb := (hc.add hf).add hl
  rw [zero_add,zero_add] at hb
  apply hb.congr
  intro i
  simp only [Function.comp_apply,Sharp.rate,Nat.cast_add,Nat.cast_ofNat]
  rw [Real.log_mul (by norm_num) (show ((n i:ℝ)+2) ≠ 0 from (size_pos (n i)).ne')]
  unfold particles
  ring

theorem powers_sharp (hd : 0 < d) (ha : 0 ≤ α) (hh : α < 7*d/12) :
    GraphCost.Sharp (extra d) (fun i => rate (Torus.profile (label hd i) α)) := by
  simp only [GraphCost.Sharp,Torus.sixth]
  exact rate_power (label hd) (extra_top hd) hd ha (by norm_num) (by linarith)

theorem powers_product (hd : 0 < d) (ha : 0 ≤ α) (hh : α < 7*d/12)
    (hz : 0 ≤ Jz) (hj : Jz < J) (hp : 0 < p) (hp' : p < 1) :
    ProductCost.Family (n:=extra d) (fun i => output (power hd α J Jz i) p)
      p (J-Jz) (fun i => budget J Jz (inverseTemp J p) (gap d α) (Torus.profile (label hd i) α)) := by
  have hα : α < (d:ℝ) := by linarith only [ha,hh]
  exact fixed_product (diffuse (label hd) (extra_top hd) hd ha hα)
    (gap_pos hd hα) hz hj hp hp' (powers_sharp hd ha hh)

end Squeezing.WeightedTorque
