module

public import Kpz.Profile.WaveSmoothScale

/-!
# Comparing the local and global errors

At the chosen distance to fusion the square root of the local error
is at most a constant times N⁻²²⁵. Summing over at most twice N¹⁰⁰
unit intervals leaves a first-moment error of order N⁻¹²⁵.
-/

@[expose] public section
noncomputable section

open Real Filter Set
open scoped Topology

namespace Kpz.Profile.Cut.Smear

variable {c C N s D M : ℝ}

def localError (C N : ℝ) := C*4^24*N^(-225:ℝ)

lemma localError_pos (hC : 1 ≤ C) (hN : 1 ≤ N) : 0 < localError C N := by
  have := zero_lt_one.trans_le hC
  have := zero_lt_one.trans_le hN
  unfold localError
  positivity

lemma localError_sq (hC : 1 ≤ C) (hN : 1 ≤ N) (hs : 1 ≤ s) (hs' : s ≤ 3*N)
    (hM : 2 ≤ M) (hM' : M ≤ N^(100:ℝ)) (hd : D^2 ≤ 1) :
    C*D^2*(s+M)^24*N^(-10000:ℝ) ≤ localError C N^2 := by
  have hn := zero_lt_one.trans_le hN
  have hc := zero_lt_one.trans_le hC
  have h₁ : N ≤ N^(100:ℝ) := Real.self_le_rpow_of_one_le hN (by norm_num)
  have h₂ : s+M ≤ 4*N^(100:ℝ) := by linarith
  have h₃ : (N^(100:ℝ))^24*N^(-10000:ℝ) ≤ (N^(-225:ℝ))^2 := by
    rw [← Real.rpow_mul_natCast hn.le,← Real.rpow_add hn,← Real.rpow_mul_natCast hn.le]
    exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  calc
    _ ≤ C*1*(4*N^(100:ℝ))^24*N^(-10000:ℝ) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hd hc.le)
        (pow_le_pow_left₀ (by linarith) h₂ _) (by positivity) (by positivity)) (by positivity)
    _ = C*4^24*((N^(100:ℝ))^24*N^(-10000:ℝ)) := by rw [mul_one,mul_pow]; ac_rfl
    _ ≤ (C*4^24)^2*(N^(-225:ℝ))^2 := by
      have h₄ : 1 ≤ C*4^24 := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by norm_num))
      exact mul_le_mul (le_self_pow₀ h₄ (by decide : (2:ℕ) ≠ 0)) h₃ (by positivity) (sq_nonneg _)
    _ = _ := (mul_pow _ _ _).symm

variable {L T : ℝ}

lemma total_loss (hC : 1 ≤ C) (hN : 1 ≤ N) (hL : 0 < L)
    (hM : M ≤ N^(100:ℝ)) (h : M⁻¹^2 ≤ T*(N^(-125:ℝ)+D^2)) (x : ℝ) :
    2*M*(L*localError C N) + M⁻¹^2*(16*π*L*(1+x^2)) ≤
      (2*L*C*4^24+16*π*L*T)*(1+x^2)*(N^(-125:ℝ)+D^2) := by
  have hn := zero_lt_one.trans_le hN
  have hc := zero_lt_one.trans_le hC
  have h₁ : N^(100:ℝ)*N^(-225:ℝ) = N^(-125:ℝ) := by rw [← Real.rpow_add hn]; norm_num
  have h₂ : 2*M*(L*localError C N) ≤ 2*L*C*4^24*N^(-125:ℝ) := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM (show (0:ℝ) ≤ 2 by norm_num))
      (mul_pos hL (localError_pos hC hN)).le).trans_eq ?_
    rw [← h₁]
    unfold localError
    ac_rfl
  rw [add_mul,add_mul]
  refine add_le_add (h₂.trans ?_) ?_
  · exact mul_le_mul (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (sq_nonneg _)))
      (le_add_of_nonneg_right (sq_nonneg _)) (by positivity) (by positivity)
  exact (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq (by ac_rfl)

end Kpz.Profile.Cut.Smear
