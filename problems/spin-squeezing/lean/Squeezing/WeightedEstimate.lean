module

public import Squeezing.WeightedMoment

@[expose] public section

/-!
# Uniform control by three static source pressures
-/

noncomputable section
namespace Squeezing.WeightedTorque
open ChainOperators Conjecture GuardHilbert HybridGibbs Mixed MixedNoise
open GraphEnergy GraphEnergy.Thermal GraphEnergy.MeanField ProductEnergy
open Velocity Velocity.Pointer TowerIdentity
open Ward hiding ad
open scoped InnerProductSpace
variable {N : ℕ} {σ L R A B G T D : Op N} {x s t b z C K : ℝ}


variable {q r M : ℝ}

def allowance (M C z : ℝ) := 1+M+C+(1+M+C)/z

theorem allowance_one (hM : 0 ≤ M) (hc : 0 ≤ C) (hz : 0 < z) :
    1 ≤ allowance M C z := by
  unfold allowance
  exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_nonneg_right hM) hc)
    (by positivity)

def coefficient (K M C z : ℝ) := multiplier K z * allowance M C z

theorem coefficient_pos (hK : 0 ≤ K) (hM : 0 ≤ M) (hc : 0 ≤ C) (hz : 0 < z) :
    0 < coefficient K M C z :=
  mul_pos (multiplier_pos hK hz) (zero_lt_one.trans_le (allowance_one hM hc hz))

theorem estimate (d : Frame σ L) (h : Controlled T G D K) (hD : D.toLinearMap.IsSymmetric)
    (hM : 0 ≤ M) (hc : 0 ≤ C) (hz : 0 < z)
    (hr : 1 ≤ r)
    (he : rms σ (mismatch L G q) ≤ M*r)
    (hp : Capped (G + (z:ℂ) • T) (q+C*r))
    (hm : Capped (G + ((-z:ℝ):ℂ) • T) (q+C*r))
    (hd : Capped (G + (z:ℂ) • D) (q+C*r)) :
    rms σ T ≤ coefficient K M C z * r := by
  have hr' := zero_lt_one.trans_le hr
  have ha := allowance_one hM hc hz
  have ht := le_mul_of_one_le_left hr'.le ha
  have hf := mismatch_shift d G q (le_add_of_nonneg_right (mul_nonneg hc hr'.le))
  have hj : 0 ≤ (1+M+C)/z*r := by positivity
  rw [coefficient,mul_assoc]
  apply moment d h hp hm hz (hr.trans ht)
  · have hw := mean_source d h.energy hD hd
    apply le_of_mul_le_mul_left _ hz
    have hq : z*(allowance M C z*r) = z*((1+M+C)*r) + (1+M+C)*r := by
      unfold allowance
      rw [add_mul,mul_add,←mul_assoc z ((1+M+C)/z),mul_div_cancel₀ _ hz.ne']
    rw [hq]
    linarith only [hw,hf,he,hr,show 0 ≤ z*((1+M+C)*r) by positivity]
  unfold allowance
  linarith only [hf,he,hj,hr',mul_nonneg hM hr'.le,mul_nonneg hc hr'.le]

end Squeezing.WeightedTorque
