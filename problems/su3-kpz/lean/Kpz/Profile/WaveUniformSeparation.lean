module

public import Kpz.Profile.WaveUniformShape
public import Kpz.Profile.WaveUniformEffective
public import Kpz.Profile.WaveReferenceWidth

/-!
# Separation of the spatial profiles at fixed colour

The same two points test every positive dilation of a proposed
spatial density. The first controls its scale and the second compares
the shapes at that scale. The estimates required here concern only
small rapidity steps and the two limiting densities.
-/

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate

variable {S : ℕ → Type*} [∀ d, MeasurableSpace (S d)]
  {D : ∀ d, Cut (S d)} {Z : ℝ → ℝ → ℝ} {d : ℕ}
  {f w V : ℝ → ℝ} {x : ℝ}

lemma potential_upper (hF : Shape f) (hf : ∀ y, 0 ≤ f y)
    (ha : 0 < potential f 1 0) (hb : potential f 1 0 ≤ 1.245) (hx : x ∈ Icc (0:ℝ) 5) :
    potential f 1 x ≤ 6.245 := by
  have hl := hF.potential_lipschitz hf (integrable_of_height ha) 1 x 0
  rw [sub_zero, abs_of_nonneg hx.1] at hl
  linarith only [(abs_le.mp hl).2,hb,hx.2]

namespace Effective

variable (h : Effective D Z) (hd : Large (d:ℝ))
  (hF : Shape f) (hf : ∀ y, 0 ≤ f y)
  (ha : 1.24477 ≤ potential f 1 0) (hb : potential f 1 0 ≤ 1.245)
  (hc : normalized (potential f 1) ≤ 0.157275766)
  (hW : Shape w) (hw : ∀ y, 0 ≤ w y)
  (hk : 0 < potential w 1 0) (hl : 0.159887609 ≤ normalized (potential w 1))
  (hz : ∀ x ∈ Icc (0:ℝ) 1.8, Tendsto (fun u => Z u x) (𝓝[>] 0) (𝓝 (potential f 1 x)))
include h hd hF hf ha hb hz

theorem short_heights :
    ∀ x ∈ Icc (0:ℝ) 1.8, |(D d).limitNorm x^2 - potential f 1 x| ≤ 0.00155 := by
  intro x hx
  exact h.root hd hx (hz x hx) (potential_nonneg hf _ _)
    (by
      have hl := hF.potential_lipschitz hf (integrable_of_height (by linarith only [ha] :
        0 < potential f 1 0)) 1 x 0
      rw [sub_zero,abs_of_nonneg hx.1] at hl
      linarith only [(abs_le.mp hl).2,hb,hx.2])

include hc hW hw hk hl

/-- A fixed positive margin for the sum of two spatial discrepancies. -/
theorem gap (a : ℝ) (hp : 0 < a) :
    0.000151 < |(D d).limitNorm 0^2 - potential w a 0| +
      |(D d).limitNorm (7*potential f 1 0/5)^2 - potential w a (7*potential f 1 0/5)| := by
  have hg := width_gap ha hb hc hk hl (potential_change hW hw hk)
    (h.short_heights hd hF hf ha hb hz) a hp
  have hs (x : ℝ) : a*potential w 1 (x/a) = potential w a x := by
    rw [← potential_scale _ hp.le,mul_div_cancel₀ _ hp.ne']
  rw [hs,← zero_div a,hs] at hg
  simpa only [zero_div] using hg

/-- A single finite dimension suffices to exclude all positive widths. -/
theorem exclusion (a : ℝ) (hp : 0 < a) :
    ¬ ∀ x, (D d).limitNorm x^2 = potential w a x := by
  intro he
  have hg := h.gap hd hF hf ha hb hc hW hw hk hl hz a hp
  simp only [he,sub_self,abs_zero,add_zero] at hg
  norm_num at hg

end Effective

end Kpz.Profile.UniformColour.Certificate
