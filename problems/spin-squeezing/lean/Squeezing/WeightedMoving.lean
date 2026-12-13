module

public import Squeezing.WeightedSums

@[expose] public section

/-!
# A different entropy shift at each dyadic scale

At scale S·2^j the normalization increases by j log 4. This makes the
exponential price summable. Since the filtered mass is quadratic near
zero, the added mismatch can be absorbed in a small fraction of the
second moment, independently of the volume or the norm of the torque.
-/

noncomputable section
namespace Squeezing.WeightedTorque
open ChainOperators Conjecture GuardHilbert HybridGibbs Mixed MixedNoise
open GraphEnergy GraphEnergy.Thermal GraphEnergy.MeanField ProductEnergy
open Velocity Velocity.Pointer TowerIdentity
open Ward hiding ad
open scoped InnerProductSpace
variable {N : ℕ} {σ L R A B G T : Op N} {x s t b z C K : ℝ}

variable {D : Op N} {S : ℝ}

theorem weighted_inverse_sum (hS : 0 < S) (m : ℕ) :
    ∑ j ∈ Finset.range m, (j:ℝ)/step S j ≤ 2/S := by
  have he (i : ℕ) : 2*(i+1:ℝ)/step S i - 2*((i+1:ℕ)+1:ℝ)/step S (i+1) =
      (i:ℝ)/step S i := by
    rw [step_next,Nat.cast_add,Nat.cast_one]
    have hp := step_pos hS i
    field_simp
    ring
  have hh := Finset.sum_range_sub' (fun j : ℕ => 2*(j+1:ℝ)/step S j) m
  simp_rw [he] at hh
  rw [hh,step_zero,Nat.cast_zero,zero_add,mul_one]
  exact sub_le_self _ (div_nonneg (by positivity) (step_pos hS _).le)

theorem mass_upper (hs : 0 < s) (x : ℝ) : mass s x ≤ 2/s*x^2 := by
  rw [mass,high_eq hs,←mul_div_assoc,div_mul_eq_mul_div]
  have hh : 2*s*x^2/(s^2+x^2) ≤ 2*s*x^2/s^2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (le_add_of_nonneg_right (sq_nonneg _))
  exact hh.trans_eq (by field_simp)

theorem Spectrum.mass_mean (a : Spectrum T) (d : Frame σ L) (hs : 0 < s) :
    mean σ (a.eval (mass s)) ≤ 2/s*rms σ T^2 := by
  rw [a.mean_eval,a.second d,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm (2/s)]
  exact mul_le_mul_of_nonneg_left (mass_upper hs _) (d.density.nonneg _)

def offset (j : ℕ) := j*Real.log 4

theorem offset_cost (hS : 0 < S) (j : ℕ) (C : ℝ) :
    8*Real.exp (C-(C+offset j))*step S j = 8*S^2*(1/step S j) := by
  rw [offset,show C-(C+j*Real.log 4) = -(j*Real.log 4) by ring,Real.exp_neg,
    Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<4),step,
    show (4:ℝ) = 2^2 by norm_num,←pow_mul,mul_comm 2 j,pow_mul]
  field_simp

theorem shift_cost (a : Spectrum T) (d : Frame σ L) (hS : 0 < S) (j : ℕ) (G : Op N)
    (C : ℝ) : mean σ (a.eval (mass (step S j))*mismatch L G (C+offset j)) ≤
      mean σ (a.eval (mass (step S j))*mismatch L G C) +
      6*rms σ T^2*((j:ℝ)/step S j) := by
  have hv : mismatch L G (C+offset j) = mismatch L G C + ((offset j):ℂ) • (1:Op N) := by
    rw [mismatch,mismatch,Complex.ofReal_add,add_smul (C:ℂ) (offset j:ℂ) (1:Op N)]
    abel
  rw [hv,mul_add,mean_add,scalar_right,mul_one,mean_scale]
  apply add_le_add le_rfl
  have hs := step_pos hS j
  have ho : 0 ≤ offset j := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  refine (mul_le_mul_of_nonneg_left (a.mass_mean d hs) ho).trans ?_
  have hh : offset j ≤ j*3 := mul_le_mul_of_nonneg_left
    (by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]) (Nat.cast_nonneg _)
  exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq (by ring)

theorem moving_test (d : Frame σ L) (h : Controlled T G D K)
    (a : Spectrum T) (hS : 0 < S) (hb : 4*K ≤ S)
    (hp : Capped (G + (z:ℂ) • T) C) (hm : Capped (G + ((-z:ℝ):ℂ) • T) C) (j : ℕ) :
    z * mean σ (a.eval (response (step S j))) ≤
      (8*S^2+4*K*mean σ D)*(1/step S j) +
      mean σ (a.eval (mass (step S j))*mismatch L G C) +
      6*rms σ T^2*((j:ℝ)/step S j) := by
  have hi := scaled_test d h a (step_pos hS j) (hb.trans (step_ge hS j))
    hp hm (C+offset j)
  rw [offset_cost hS] at hi
  linarith only [hi,shift_cost a d hS j G C]

end Squeezing.WeightedTorque
