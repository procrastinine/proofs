module

public import Squeezing.WeakAxisMinimumReadout

@[expose] public section

/-!
# The time interval that can contain the first minimum

For shear bounded below by a positive multiple of the cube root
scale, absorb the constant part of the action error into its slope.
At earlier times spin uncertainty alone excludes minimizers.
-/

noncomputable section
namespace Squeezing.WeakAxis
namespace Minimum
open ChainOperators Conjecture Mixed MixedNoise OAT CubicTime PairNoise
  GraphCost Parity GraphSpin.Angle
open Velocity (translate translate_sub translate_smul)
open Filter
open scoped Topology InnerProductSpace

variable {n : ℕ → ℕ} {H : ∀ k, Op (n k+2)} {a δ t z : ℕ → ℝ}
  {κ c b : ℝ}


variable {m : ℕ} {ρ : Op (m+2)} {s e : ℝ}

def slope (m : ℕ) (c e : ℝ) := 2*(1+1/c)*e*Real.sqrt (scale m)

theorem tolerance_bound (hc : 0 < c) (he : 0 ≤ e) (hs : c*scale m ≤ s) :
    tolerance m s e ≤ |s| *slope m c e / Real.sqrt (particles m) := by
  have hn := scale_positive m
  have ht := (mul_pos hc hn).le.trans hs
  rw [tolerance,slope,abs_of_nonneg ht,root_scale]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hs he]

theorem Readout.transfer (h : Readout ρ s e) (hc : 0 < c) (he : 0 ≤ e)
    (hs : c*scale m ≤ s) : Transfer ρ s (slope m c e) := by
  have hi := tolerance_bound hc he hs
  refine ⟨⟨h.compare.centered,le_rfl,h.compare.shear.trans hi,h.compare.residual.trans hi⟩,
    h.contrast.trans ?_⟩
  rw [zero_mul,add_zero]
  refine (div_le_div_of_nonneg_right hi (Real.sqrt_nonneg _)).trans_eq ?_
  rw [div_div,←sq,Real.sq_sqrt (size_pos _).le]

theorem Readout.cross (h : Readout ρ s e) :
    |MixedNoise.cross ρ| ≤ |s| + tolerance m s e := by
  linarith only [shear_bound m s,h.compare.shear,
    abs_sub_abs_le_abs_sub (MixedNoise.cross ρ) (Mixed.shear m 1 (s/particles m))]

theorem Readout.uncertainty (h : Readout ρ s e) (hp : magnetization ρ ≠ 0) :
    1 ≤ cost ρ*(2+MixedNoise.cross ρ^2) := by
  have ht := h.compare.centered.trial_positive hp
  have hc := h.compare.centered.cost_positive hp
  have hl : 1 ≤ trialCost ρ*(1+MixedNoise.cross ρ^2) := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero hp)
    rw [mul_one,mul_left_comm,Centered.trial_identity hp]
    exact h.compare.centered.det_lower
  apply le_of_mul_le_mul_left _ ht
  linear_combination h.compare.centered.trial_le hp + cost ρ * hl

theorem Readout.early (h : Readout ρ s e) (hp : magnetization ρ ≠ 0)
    (hn : 64 ≤ scale m) (he : e ≤ 1) (hs : 0 ≤ s) (ht : s ≤ (1/8)*scale m) :
    4 ≤ scale m^2 * cost ρ := by
  have hx := scale_positive m
  have hb : |MixedNoise.cross ρ| ≤ scale m/4 := by
    refine h.cross.trans ?_
    rw [abs_of_nonneg hs,tolerance]
    have hs' : s/scale m ≤ 1/8 := (div_le_iff₀ hx).mpr ht
    linarith only [hn,ht,hs',mul_le_mul_of_nonneg_right he
      (show 0 ≤ 1+s/scale m by positivity)]
  have hy := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at hy
  have hu : 4*(2+MixedNoise.cross ρ^2) ≤ scale m^2 := by nlinarith
  linarith only [h.uncertainty hp,
    mul_le_mul_of_nonneg_left hu (h.compare.centered.cost_positive hp).le]

theorem sharp_slope (n : ℕ → ℕ) (c : ℝ) (he : Tendsto δ atTop (𝓝 0)) :
    Sharp n (fun k => slope (n k) c (δ k)) := by
  have hh := he.const_mul (2*(1+1/c))
  rw [mul_zero] at hh
  apply hh.congr'
  filter_upwards with k
  rw [slope,mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (scale_positive _)).ne']

theorem Protocol.sequence (p : Protocol n H a δ) (hc : 0 < c)
    (ht : ∀ᶠ k in atTop, 0 ≤ t k)
    (hs : ∀ᶠ k in atTop, c*scale (n k) ≤ a k*t k/2) :
    GraphCost.Sequence (n:=n) (fun k => quench (H k) (t k))
      (fun k => a k*t k/2) (fun k => slope (n k) c (δ k)) := by
  refine ⟨p.size,?_,(sharp_slope n c p.error).critical.small p.size⟩
  filter_upwards [p.readout,ht,p.nn,hs] with k hk hu hv hw
  exact (hk _ hu).transfer hc hv hw

end Minimum
end Squeezing.WeakAxis
