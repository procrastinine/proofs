import Kpz.Profile.ScatterOpticalRectangle
import Kpz.Profile.WaveFrequencyScaling

/-!
# Variance ratios of the rectangular rows

At height a, the ratio of the charge variance to the squared width
tends to a(d-a)/(d²-1). A rectangle of height equal to the integer
part of d/2 maximizes this quantity and gives at least one quarter
in every dimension.
-/

noncomputable section
open Real Filter Topology

namespace Kpz.Profile.Optical
open Scatter.RectangleModule

variable {d a : ℕ}

lemma varianceRatio_pos (hd : 2 ≤ d) (ha : 1 ≤ a) (ha' : a < d) :
    0 < varianceRatio d a := by
  have ha₀ : 0 < (a:ℝ) := by exact_mod_cast ha
  have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have hp : (a:ℝ) < d := by exact_mod_cast ha'
  exact div_pos (mul_pos ha₀ (sub_pos.mpr hp)) (by nlinarith)

lemma varianceRatio_upper (hd : 2 ≤ d) (a : ℕ) : varianceRatio d a ≤ 1/3 := by
  have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  unfold varianceRatio
  rw [div_le_iff₀ (by nlinarith : 0 < (d:ℝ)^2-1)]
  nlinarith [sq_nonneg ((d:ℝ) - 2*a)]

private lemma parity_balance (d a : ℕ) :
    ((d:ℝ) - 2*((d/2:ℕ):ℝ))^2 ≤ ((d:ℝ) - 2*a)^2 := by
  rcases le_total a (d/2) with h|h
  · have h₁ : (a:ℝ) ≤ (d/2:ℕ) := by exact_mod_cast h
    have h₂ : 2*((d/2:ℕ):ℝ) ≤ d := by exact_mod_cast (show 2*(d/2) ≤ d by omega)
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  · rcases h.eq_or_lt with h|h
    · rw [h]
    have h₁ : ((d/2:ℕ):ℝ) + 1 ≤ a := by exact_mod_cast (show d/2 + 1 ≤ a by omega)
    have h₂ : 2*((d/2:ℕ):ℝ) ≤ d := by exact_mod_cast (show 2*(d/2) ≤ d by omega)
    have h₃ : (d:ℝ) ≤ 2*((d/2:ℕ):ℝ) + 1 := by exact_mod_cast (show d ≤ 2*(d/2)+1 by omega)
    rw [← neg_sq ((d:ℝ)-2*a)]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _

theorem varianceRatio_max (hd : 2 ≤ d) (a : ℕ) :
    varianceRatio d a ≤ varianceRatio d (d/2) := by
  have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  exact div_le_div_of_nonneg_right (by nlinarith [parity_balance d a]) (by nlinarith)

theorem varianceRatio_half (hd : 2 ≤ d) : 1/4 ≤ varianceRatio d (d/2) := by
  have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have h₁ : 2*((d/2:ℕ):ℝ) ≤ d := by exact_mod_cast (show 2*(d/2) ≤ d by omega)
  have h₂ : (d:ℝ) ≤ 2*((d/2:ℕ):ℝ) + 1 := by exact_mod_cast (show d ≤ 2*(d/2)+1 by omega)
  unfold varianceRatio
  rw [le_div_iff₀ (by nlinarith : 0 < (d:ℝ)^2-1)]
  have h₃ : ((d:ℝ)-2*((d/2:ℕ):ℝ))^2 ≤ 1^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  linarith

lemma tendsto_rowDenom (a : ℕ) (r : ℝ) :
    Tendsto (fun s : ℕ => rowDenom a s (r*s)/(s:ℝ)^2) atTop (𝓝 (r^2+1/4)) := by
  have hi : Tendsto (fun s : ℕ => (a:ℝ)/(s:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have he := ((((hi.const_add 1).pow 2).div_const 4).const_add (r^2))
  rw [add_zero,one_pow] at he
  refine he.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with s hs
  have hs' : (s:ℝ) ≠ 0 := by exact_mod_cast hs
  unfold rowDenom halfWidth
  field_simp
  ring

lemma tendsto_rowVariance (d a : ℕ) [NeZero d] :
    Tendsto (fun s : ℕ => rowVariance d a s/(s:ℝ)^2) atTop (𝓝 (varianceRatio d a)) := by
  have hi : Tendsto (fun s : ℕ => (d:ℝ)/(s:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have he := (hi.add_const 1).const_mul (varianceRatio d a)
  rw [zero_add,mul_one] at he
  refine he.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with s hs
  have hs' : (s:ℝ) ≠ 0 := by exact_mod_cast hs
  rw [rowVariance_factor]
  field_simp

end Kpz.Profile.Optical
