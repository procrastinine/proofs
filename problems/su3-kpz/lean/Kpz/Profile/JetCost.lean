import Kpz.Profile.WaveSmoothScale
import Kpz.Profile.WaveAngleLogRate
import Kpz.Profile.JetSide

/-!
# Uniform scalar bounds at the interior pair of contours

The two logarithms arise from the width and from the distance to
the fusion point. Only a polynomial weight in the difference of
rapidities remains to be integrated.
-/
noncomputable section

open Real Filter Set MeasureTheory

namespace Kpz.Profile.Cut.Jet
open Scatter.Cell

variable {d : ℕ}


def gap (N : ℝ) := 1 - (N^(-10000:ℝ))^24

def allowance (N D : ℝ) := D^2 * log (2*N)^7 + N^(-125:ℝ)

variable {N D L B C s t : ℝ}

lemma gap_bounds (hn : 2 ≤ N) :
    1/2 ≤ gap N ∧ gap N < 1 ∧ 1-gap N ≤ N^(-125:ℝ) := by
  obtain ⟨ha,hb,hc,hd⟩ := Smear.fusion_parameter hn
  refine ⟨hc,hd.2,?_⟩
  rw [gap,sub_sub_cancel]
  exact (pow_le_of_le_one ha.le hb (by decide : (24:ℕ) ≠ 0)).trans
    (rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))

lemma log_min (hn : 2 ≤ N) : 1 ≤ log (2*N) := by
  have h := (Angle.log_scale (show (1:ℝ) ≤ 1 by norm_num)).1
  rw [mul_one] at h
  rw [log_mul (by norm_num) (by linarith : N ≠ 0)]
  linarith [log_le_log (by norm_num) hn]

lemma allowance_nonneg (hn : 2 ≤ N) (D : ℝ) : 0 ≤ allowance N D := by
  have h := zero_le_one.trans (log_min hn)
  have hn' : 0 ≤ N := by linarith
  unfold allowance
  positivity

lemma allowance_large (hn : 2 ≤ N) (D : ℝ) :
    N^(-125:ℝ) + D^2 ≤ allowance N D := by
  rw [allowance,add_comm]
  exact add_le_add_left (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (log_min hn))) _

lemma log_window (hn : 2 ≤ N) (hs : 1 ≤ s) (hs' : s ≤ 3*N) :
    log (2*s) ≤ 3 * log (2*N) ∧
    0 ≤ log (2*s/(1-gap N)) ∧ log (2*s/(1-gap N)) ≤ 240003 * log (2*N) := by
  have hN : 0 < N := by linarith
  have hS : 0 < s := by linarith
  have hl : log (2*s) ≤ 3 * log (2*N) := by
    rw [←show ((3:ℕ):ℝ) = 3 by norm_num,←log_pow]
    apply log_le_log (by positivity)
    nlinarith [show 0 ≤ N^2*(N-1) from mul_nonneg (sq_nonneg _) (by linarith : 0 ≤ N-1)]
  refine ⟨hl,?_⟩
  rw [gap,sub_sub_cancel, log_div (by positivity) (by positivity),log_pow, log_rpow hN]
  have hp : 0 ≤ log (2*s) := log_nonneg (by linarith)
  have hq : 0 ≤ log N := log_nonneg (by linarith)
  have hr : log N ≤ log (2*N) := log_le_log hN (by linarith)
  constructor <;> push_cast <;> linarith

def loss (L C B : ℝ) := 4 * (3^5*(240003^2+1)*L + 24*C*3 + 2*B*3)

lemma loss_pos (hl : 0 < L) (hc : 0 < C) (hb : 0 < B) : 0 < loss L C B := by
  unfold loss
  positivity

lemma channel_cost (hl : 0 < L) (hc : 0 < C) (hb : 0 < B)
    (hn : 2 ≤ N) (hs : 1 ≤ s) (hs' : s ≤ 3*N) (D x u : ℝ) :
    L * D^2 * (s+|u|)^2 * log (2*s)^5 * log (2*s/(1-gap N))^2 +
    L * D^2 * (s+|u|)^2 * log (2*s)^5 +
    24*(C * D^2 * (s+|u|+|x|)^2 * log (2*s) * (1+|u-x|)^2) +
    2*(B * D^2 * (s+|u|)^2 * log (2*s)) ≤
      loss L C B * allowance N D * (s+|x|)^2 * (1+|u-x|)^4 := by
  let z := log (2*N)
  let X := s + |x|
  let Y := 1+|u-x|
  have hz : 1 ≤ z := log_min hn
  have hX : 1 ≤ X := hs.trans (le_add_of_nonneg_right (abs_nonneg x))
  have hY : 1 ≤ Y := le_add_of_nonneg_right (abs_nonneg _)
  have hp : 0 ≤ s := by linarith
  have hu : s+|u|+|x| ≤ 2*X*Y := by
    have ha : |u| ≤ |x|+|u-x| := by linarith [abs_sub_abs_le_abs_sub u x]
    unfold Y X
    nlinarith [mul_le_mul_of_nonneg_right hX (abs_nonneg (u-x))]
  have hv : s+|u| ≤ 2*X*Y := (le_add_of_nonneg_right (abs_nonneg _)).trans hu
  have ht : 0 ≤ log (2*s) := log_nonneg (by linarith)
  obtain ⟨ht₁,ht₂,ht₃⟩ := log_window hn hs hs'
  have hZ : 0 ≤ z := by linarith
  have hY' : 0 ≤ Y := by linarith
  have hX' : 0 ≤ X := by linarith
  have ha : L * D^2 * (s+|u|)^2 * log (2*s)^5 ≤
      L*D^2*(2*X*Y)^2*(3*z)^5 := by gcongr
  have hb' : 1 ≤ Y^2 := one_le_pow₀ hY
  have hz' : 1 ≤ z^2 := one_le_pow₀ hz
  have hz'' : 1 ≤ z^6 := one_le_pow₀ hz
  calc
    _ ≤ L*D^2*(2*X*Y)^2*(3*z)^5*(240003*z)^2*Y^2 +
          L*D^2*(2*X*Y)^2*(3*z)^5*z^2*Y^2 +
          24*(C*D^2*(2*X*Y)^2*(3*z)*Y^2)*z^6 +
          2*(B*D^2*(2*X*Y)^2*(3*z))*z^6*Y^2 := by
      refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
      · refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hb')
        exact mul_le_mul ha (by gcongr) (sq_nonneg _) (by positivity)
      · exact ha.trans ((le_mul_of_one_le_right (by positivity) hz').trans
          (le_mul_of_one_le_right (by positivity) hb'))
      · refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hz'')
        gcongr
      · refine le_trans ?_ ((le_mul_of_one_le_right (by positivity) hz'').trans
          (le_mul_of_one_le_right (by positivity) hb'))
        gcongr
    _ = loss L C B * (D^2 * z^7) * X^2 * Y^4 := by unfold loss; ring
    _ ≤ _ := by
      have hpos := loss_pos hl hc hb
      have hw : D^2*z^7 ≤ allowance N D := le_add_of_nonneg_right
        (Real.rpow_nonneg (by linarith : 0 ≤ N) _)
      change _ ≤ loss L C B * allowance N D * X^2 * Y^4
      gcongr

end Kpz.Profile.Cut.Jet
