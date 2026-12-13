import Kpz.Defs

/-!
# Scaling a symmetric row at fixed rapidity-to-width ratio

After division by the squared width, the spectral denominator and
the row charge variance have finite limits. The momentum and
frequency scales approach zero from above.
-/

noncomputable section
open Filter Real
open scoped Topology

namespace Kpz.Profile.Optical

theorem tendsto_scaled_W (r : ℝ) :
    Tendsto (fun s : ℕ => Wu s (r*(s:ℝ))/(s:ℝ)^2) atTop (𝓝 (r^2 + 1/4)) := by
  have hi : Tendsto (fun s : ℕ => 1/(s:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have he := ((((hi.const_add 1).pow 2).div_const 4).const_add (r^2))
  rw [add_zero,one_pow] at he
  refine he.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with s hs
  have hs' : (s:ℝ) ≠ 0 := by exact_mod_cast hs
  unfold Wu
  field_simp

theorem tendsto_scaled_gamma (d : ℕ) :
    Tendsto (fun s : ℕ => gam d s/(s:ℝ)^2) atTop (𝓝 (1/((d:ℝ)+1))) := by
  have hi : Tendsto (fun s : ℕ => (d:ℝ)/(s:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have he := (hi.const_add 1).div_const ((d:ℝ)+1)
  rw [add_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with s hs
  have hs' : (s:ℝ) ≠ 0 := by exact_mod_cast hs
  unfold gam
  field_simp

theorem tendsto_scaled_power {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : n ≠ 0) :
    Tendsto (fun s : ℕ => (α/(s:ℝ))^n) atTop (𝓝[>] 0) := by
  have hi : Tendsto (fun s : ℕ => α/(s:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_nhdsWithin_iff.mpr ⟨by simpa only [zero_pow hn] using hi.pow n,?_⟩
  filter_upwards [eventually_gt_atTop 0] with s hs
  exact pow_pos (div_pos hα (by positivity)) _

end Kpz.Profile.Optical
