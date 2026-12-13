module

public import Squeezing.WeightedInput
public import Squeezing.WeightedPowers
public import Squeezing.PolarizationDecision

@[expose] public section

/-!
# The fifth-root polarization test for bounded Frobenius square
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

theorem log_bound (hf : ∀ᶠ k in atTop, frob (T k) ≤ F) (hA : 0 < A) (b : ℕ → ℝ) :
    LogBound n b (fun k => A*initialRate (T k) (b k)) := by
  refine ⟨A,1+|F|,hA,by positivity,?_⟩
  filter_upwards [hf] with k hk
  refine ⟨mul_nonneg hA.le (zero_le_one.trans (Sharp.actual_one _ _)),
    mul_le_mul_of_nonneg_left ?_ hA.le⟩
  rw [initialRate,Polarization.price,mul_pow,Real.sq_sqrt (size_pos _).le,
    Nat.cast_add,Nat.cast_ofNat,mul_comm (b k^2)]
  exact add_le_add (add_le_add le_rfl (hk.trans (le_abs_self _))) le_rfl

theorem decision (g : Diffuse T c) (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J)
    (hu : 0 < u) (hu' : u < 1) (hb : ∀ᶠ k in atTop, 0 < b k ∧ b k ≤ u)
    (hf : ∀ᶠ k in atTop, frob (T k) ≤ F) (hC : 0 < C) :
    let ρ := fun k => DiffuseSpin.output (xxz 0 J Jz (T k)) (b k)
    let h := Tendsto (fun k => scaledInput (n k) (b k)) atTop atTop
    (Squeezes (n:=n) ρ (fun k => C*Real.sqrt (particles (n k))) ↔ h) ∧
    (Squeezes (n:=n) ρ (fun k => C*boundaryTime (n k)) ↔ h) := by
  obtain ⟨A,hA,ha⟩ := bounded_product g hc hz hj hu hu' hb
  have hl := log_bound hf hA b
  exact ⟨ha.decide hl hC,ha.decide_early hl hC⟩

open GraphEnergy.Torus
variable {d : ℕ} {α : ℝ}

theorem powers_decision (hd : 0 < d) (ha : 0 ≤ α) (hh : 2*α < d)
    (hz : 0 ≤ Jz) (hj : Jz < J) (hu : 0 < u) (hu' : u < 1)
    (hb : ∀ᶠ k in atTop, 0 < b k ∧ b k ≤ u) (hC : 0 < C) :
    let ρ := fun k => DiffuseSpin.output (power hd α J Jz k) (b k)
    let h := Tendsto (fun k => scaledInput (extra d k) (b k)) atTop atTop
    (Squeezes (n:=extra d) ρ (fun k => C*Real.sqrt (particles (extra d k))) ↔ h) ∧
    (Squeezes (n:=extra d) ρ (fun k => C*boundaryTime (extra d k)) ↔ h) := by
  have hv : α < d := by linarith only [hh,ha]
  exact decision (diffuse (label hd) (extra_top hd) hd ha hv)
    (gap_pos hd hv) hz hj hu hu' hb (Eventually.of_forall fun k =>
      frob_below (label hd k) hd (side_two (label hd k)) ha hh) hC

end Squeezing.WeightedTorque
