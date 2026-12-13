module

public import Squeezing.ChargeLimitGenerating

@[expose] public section

/-!
# A uniform estimate for the squared excess above a charge threshold
-/

noncomputable section
namespace Squeezing.ChargeLimit
open ChainOperators Conjecture GuardHilbert HybridGibbs Mixed MixedNoise
open GraphEnergy GraphEnergy.Thermal GraphEnergy.MeanField ProductEnergy
open Velocity hiding prepared
open Velocity.Pointer TowerIdentity
open Ward hiding ad
open scoped InnerProductSpace
open GibbsSymmetry Exchange FieldRotation HybridProduct SignedReadout ThermalTail SpinBath OAT
open Filter
open scoped Topology
variable {N : ℕ} {σ L R A B G T U F H : Op N} {p x h s t b z C u v q : ℝ}

open ChargeWave (phase norm_phase phase_add)
variable {f g : ℝ → ℝ} {a c y r w d m k : ℝ}

theorem excess_point (hk : 1 ≤ k) (x : ℝ) :
    max (x-k) 0 ^ 2 ≤ 4 * Real.exp (-k^2) * Real.exp (k*x) := by
  rcases le_total x k with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),zero_pow (by decide : 2 ≠ 0)]
    positivity
  have h1 : x-k ≤ 2 * Real.exp (k*(x-k)/2) := by
    nlinarith only [Real.add_one_le_exp (k*(x-k)/2),
      mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr h)]
  rw [max_eq_left (sub_nonneg.mpr h)]
  refine (pow_le_pow_left₀ (sub_nonneg.mpr h) h1 2).trans_eq ?_
  rw [mul_pow,sq (Real.exp _),←Real.exp_add,mul_assoc 4,←Real.exp_add,
    show k*(x-k)/2+k*(x-k)/2 = -k^2 + k*x by ring]
  norm_num

theorem excess_both (hk : 1 ≤ k) (x : ℝ) :
    max (|x|-k) 0 ^ 2 ≤
      4 * Real.exp (-k^2) * (Real.exp (k*x)+Real.exp (-k*x)) := by
  rw [mul_add]
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx]
    exact (excess_point hk x).trans (le_add_of_nonneg_right (by positivity))
  rw [abs_of_nonpos hx,neg_mul,←mul_neg]
  exact (excess_point hk (-x)).trans (le_add_of_nonneg_left (by positivity))

def excess (N : ℕ) (k m : ℝ) := max (|2*m/√N|-k) 0

theorem excess_second (hn : 0 < (N:ℝ)) (hk : 1 ≤ k) :
    avg N (fun m => excess N k m ^ 2) ≤ 8 * Real.exp (-(k^2/2)) := by
  refine (avg_le N (f:=fun m => excess N k m ^ 2) fun m => excess_both hk (2*m/√N)).trans ?_
  rw [avg_mul,avg_add]
  refine (mul_le_mul_of_nonneg_left (add_le_add (mgf_upper hn k) (mgf_upper hn (-k)))
    (by positivity : 0 ≤ 4 * Real.exp (-k^2))).trans_eq ?_
  rw [neg_sq,show -(k^2/2) = -k^2+k^2/2 by ring,Real.exp_add]
  ring

end Squeezing.ChargeLimit
