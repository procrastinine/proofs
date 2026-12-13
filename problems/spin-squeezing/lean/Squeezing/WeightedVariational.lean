module

public import Squeezing.WeightedMoving

@[expose] public section

/-!
# The weighted pressure inequality for a general torque
-/

noncomputable section
namespace Squeezing.WeightedTorque
open ChainOperators Conjecture GuardHilbert HybridGibbs Mixed MixedNoise
open GraphEnergy GraphEnergy.Thermal GraphEnergy.MeanField ProductEnergy
open Velocity Velocity.Pointer TowerIdentity
open Ward hiding ad
open scoped InnerProductSpace
variable {N : ℕ} {σ L R A B G T D : Op N} {x s t b z C K : ℝ}


theorem mean_range (σ : Op N) (m : ℕ) (A : ℕ → Op N) :
    mean σ (∑ i ∈ Finset.range m, A i) = ∑ i ∈ Finset.range m, mean σ (A i) := by
  induction m with
  | zero => simp [mean,basisTrace]
  | succ m ih => rw [Finset.sum_range_succ,Finset.sum_range_succ,mean_add,ih]

theorem Controlled.mean_nonneg (h : Controlled T G D K) (d : Frame σ L) :
    0 ≤ mean σ D := by
  obtain ⟨ι,hi,F,hf,_⟩ := h.fields
  rw [d.diagonal]
  refine Finset.sum_nonneg fun i _ => mul_nonneg (d.pos i).le ?_
  rw [←hf]
  exact form_pos _ _

theorem sum_tests (d : Frame σ L) (h : Controlled T G D K)
    (a : Spectrum T) {S : ℝ} (hS : 0 < S) (hb : 4*K ≤ S)
    (hp : Capped (G + (z:ℂ) • T) C) (hm : Capped (G + ((-z:ℝ):ℂ) • T) C)
    (m : ℕ) :
    z * mean σ (a.total response S m) ≤
      (8*S^2+4*K*mean σ D)*(2/S) + 8*rms σ T*rms σ (mismatch L G C) +
        6*rms σ T^2*(2/S) := by
  have hh := Finset.sum_le_sum (s:=Finset.range m) fun j _ => moving_test d h a hS hb hp hm j
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at hh
  have hx := a.price hS m d (mismatch L G C)
  rw [a.total_sum,Finset.sum_mul,mean_range] at hx
  rw [a.total_sum,mean_range]
  refine hh.trans (add_le_add (add_le_add ?_ hx) ?_)
  · have hd := h.mean_nonneg d
    have hk := h.nonneg
    exact mul_le_mul_of_nonneg_left (inverse_sum hS m) (by positivity)
  exact mul_le_mul_of_nonneg_left (weighted_inverse_sum hS m) (by positivity)

/-- The smallest test scale absorbs the shift price in one quarter
of the response. It is independent of the ambient dimension. -/
def baseline (K z : ℝ) := 4*K+1+48/z

theorem baseline_one (hk : 0 ≤ K) (hz : 0 < z) : 1 ≤ baseline K z := by
  unfold baseline
  linarith only [hk,show 0 ≤ (48:ℝ)/z by positivity]

theorem absorb_shift (hk : 0 ≤ K) (hz : 0 < z) (x : ℝ) :
    6*x^2*(2/baseline K z) ≤ z*x^2/4 := by
  have hS := zero_lt_one.trans_le (baseline_one hk hz)
  have hb : (48:ℝ)/z ≤ baseline K z := le_add_of_nonneg_left (by positivity)
  rw [div_le_iff₀ hz] at hb
  rw [←mul_div_assoc,div_le_div_iff₀ hS (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg x)]

theorem variational (d : Frame σ L) (h : Controlled T G D K)
    (hp : Capped (G + (z:ℂ) • T) C) (hm : Capped (G + ((-z:ℝ):ℂ) • T) C)
    (hz : 0 < z) :
    z * (rms σ T^2/4 - baseline K z^2) ≤
      16*baseline K z + 8*rms σ T*rms σ (mismatch L G C) + 8*K*mean σ D := by
  have h₁ := baseline_one h.nonneg hz
  have hS := zero_lt_one.trans_le h₁
  obtain ⟨m,hlo,_⟩ := last_step hS ‖T‖
  let a := diagonalize h.torque
  have hb : 4*K ≤ baseline K z := by
    unfold baseline
    linarith only [show 0 ≤ (48:ℝ)/z by positivity]
  have hs := sum_tests d h a hS hb hp hm m
  have hw := (mul_le_mul_of_nonneg_left (a.response_bound hS hlo d) hz.le).trans hs
  rw [add_mul (8*baseline K z^2),show 8*baseline K z^2*(2/baseline K z) =
      16*baseline K z by field_simp; norm_num] at hw
  have hy : 2 / baseline K z ≤ 2 := div_le_self (by norm_num) h₁
  have hd := mul_le_mul_of_nonneg_left hy (mul_nonneg h.nonneg (h.mean_nonneg d))
  linarith only [hw,hd,absorb_shift h.nonneg hz (rms σ T)]

end Squeezing.WeightedTorque
