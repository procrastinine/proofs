module

public import Quench.Massive.Midpoint

/-!
# The prefactor and cancellation at half a turn for the integrated-density grid
-/

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace Quench.Bethe.Massive

variable {n j : ℕ} {r a b : ℝ} {z c : ℂ}

variable {A B : ℝ}

def ratio (A B : ℝ) := (A-B)/(A+B)

def height (A B : ℝ) := (A+B)/2

def elliptic (A B : ℝ) (z : ℂ) := (height A B:ℂ) * profile (ratio A B) z

def bulk (A B : ℝ) := height A B * corr (ratio A B) 0

def leading (A B : ℝ) (n : ℕ) := height A B / √π * amplitude n (ratio A B)

def scale (r : ℝ) (n : ℕ) := r^n / √(n:ℝ)

def remainderCost (A B : ℝ) (n : ℕ) (c : ℂ) :=
  (n:ℝ) * height A B * (2*(1-ratio A B^2)⁻¹*(ratio A B^n * widthFactor c)^2*
    (1-ratio A B^n * widthFactor c)⁻¹)

theorem leading_eq (A B : ℝ) (n : ℕ) :
    leading A B n = height A B * (2 * n * √(n:ℝ) * (-1)^(n+1)) * corr (ratio A B) n := by
  rw [leading,amplitude]
  field_simp

variable (hb : 0 < B) (ha : B < A)
include hb ha

theorem ratio_pos : 0 < ratio A B := div_pos (by linarith) (by linarith)
theorem ratio_lt : ratio A B < 1 := (div_lt_one (by linarith : 0 < A+B)).mpr (by linarith)
theorem height_pos : 0 < height A B := by unfold height; linarith

theorem leading_constant : height A B / √π * √(1-ratio A B^2) = √(A*B/π) := by
  have hr := ratio_pos hb ha
  have hr' := ratio_lt hb ha
  have hx : 0 < 1 - ratio A B^2 := by nlinarith
  have hy : 0 < height A B := height_pos hb ha
  have hz : 0 < A := hb.trans ha
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,div_pow,sq_sqrt pi_pos.le,sq_sqrt hx.le,sq_sqrt (by positivity)]
  unfold ratio height
  field_simp
  ring

theorem leading_error (hn : 0 < n) :
    (n:ℝ) * |leading A B n - √(A*B/π)| ≤ height A B / √π * errorBound (ratio A B) := by
  have hh := height_pos hb ha
  rw [leading,← leading_constant hb ha,← mul_sub,abs_mul,abs_of_pos
    (show 0 < height A B / √π by positivity),mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (amplitude_error (ratio_pos hb ha) (ratio_lt hb ha) hn) (by positivity)

theorem leading_limit : Tendsto (leading A B) atTop (𝓝 (√(A*B/π))) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_const_nhds.div_atTop (a := height A B / √π * errorBound (ratio A B))
      tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Real.norm_eq_abs,le_div_iff₀ (by exact_mod_cast hn : 0 < (n:ℝ)),mul_comm]
  exact leading_error hb ha hn

theorem grid_error (hn : 0 < n) (hq : ratio A B^n * widthFactor c < 1) :
    ‖(n:ℂ) * (average n c (elliptic A B) - bulk A B) -
      ↑(scale (ratio A B) n * leading A B n) * Complex.cos (π*c)‖ ≤
      remainderCost A B n c := by
  have h := profile_average (ratio_pos hb ha) (ratio_lt hb ha) hn hq
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hh := height_pos hb ha
  have hs : scale (ratio A B) n * leading A B n =
      ratio A B ^ n * height A B * (2*n*(-1)^(n+1)) * corr (ratio A B) n := by
    rw [scale,leading_eq]
    field_simp
  have he : average n c (elliptic A B) = height A B * average n c (profile (ratio A B)) := by
    unfold average elliptic
    rw [← mul_sum,mul_left_comm]
  rw [remainderCost,he,hs,bulk]
  let w : ℂ := n * (height A B:ℂ)
  have hw : ‖w‖ = n * height A B := by
    simp [w,abs_of_pos hh]
  have h' := mul_le_mul_of_nonneg_left h (norm_nonneg w)
  rw [← norm_mul,hw] at h'
  convert h' using 2
  unfold w
  push_cast
  ring

theorem half_error (hn : 0 < n) :
    ‖(n:ℂ) * (average n (1/2) (elliptic A B) - bulk A B)‖ ≤ remainderCost A B n (1/2) := by
  have hq : ratio A B^n * widthFactor (1/2) < 1 := by
    simpa [widthFactor] using pow_lt_one₀ (ratio_pos hb ha).le (ratio_lt hb ha) hn.ne'
  have h := grid_error hb ha hn hq
  rwa [show (π:ℂ)*(1/2) = (π:ℂ)/2 by ring,Complex.cos_pi_div_two,mul_zero,sub_zero] at h

end Quench.Bethe.Massive
end
