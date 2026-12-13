module

public import Squeezing.PolarizationReading

@[expose] public section

/-!
# A uniform comparison between the optimized detector and charge regression
-/

noncomputable section
namespace Squeezing.Polarization
open ChainOperators Mixed MixedNoise OAT CubicTime PairNoise
open GraphCost (compactness particles_top)
open Filter
open scoped Topology


theorem shear_scale {m : ℕ} {b : ℝ} (hb : 0 ≤ b) (t : ℝ) :
    b*t = coordinate m b t * radius m b^2 := by
  have hn := size_pos m
  rw [coordinate,mul_assoc,←pow_succ',rad_cube _ hb]
  field_simp

variable {m : ℕ} {b t g : ℝ} {σ : Op (m+2)}

theorem regression_gain (h : Centered σ) (hs : magnetization σ ≠ 0) (hb : 0 < b)
    (hg : cross σ = b*t*g) :
    (factor m b *trialCost σ)⁻¹ =
      ((magnetization σ/b)^2 / (spinDet σ/weight (coordinate m b t))) *
        (((radius m b)⁻¹)^4/weight (coordinate m b t) + g^2 *gain (coordinate m b t)) := by
  have hd := (sq_pos_of_ne_zero hs).trans_le h.det_lower
  have hw := weight_pos (coordinate m b t)
  have hv := rad_pos m hb
  rw [factor,trialCost,hg,shear_scale (m:=m) hb.le t,gain]
  field_simp

theorem detector_gain (h : Centered σ) (hs : magnetization σ ≠ 0) (hb : 0 < b) :
    |(factor m b *cost σ)⁻¹-(factor m b *trialCost σ)⁻¹| ≤
      (magnetization σ/b)^2 * ((radius m b)⁻¹)^4 := by
  have hp := factor_pos m hb
  have hv := rad_pos m hb
  have hc := h.cost_positive hs
  have ht := h.trial_positive hs
  obtain ⟨hl,hu⟩ := h.cost_bounds hs
  have hn := one_div_le_one_div_of_le (mul_pos hp hc) (mul_le_mul_of_nonneg_left hu hp.le)
  rw [one_div,one_div] at hn
  rw [abs_of_nonneg (sub_nonneg.mpr hn)]
  have he : (magnetization σ/b)^2 * ((radius m b)⁻¹)^4 =
      magnetization σ^2/factor m b := by
    rw [factor]
    field_simp
  rw [he]
  rw [div_le_iff₀ (by positivity)] at hl
  field_simp
  linarith

theorem frame_term {x : ℕ → ℝ} {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) :
    Tendsto (fun k => ((r k)⁻¹)^4/weight (x k)) atTop (𝓝 0) := by
  have he := hr.inv_tendsto_atTop.pow 4
  rw [zero_pow (by decide : 4 ≠ 0)] at he
  refine squeeze_zero (fun k => div_nonneg (by positivity) (weight_pos _).le)
    (fun k => div_le_self (by positivity) (one_le_weight _)) he

end Squeezing.Polarization
