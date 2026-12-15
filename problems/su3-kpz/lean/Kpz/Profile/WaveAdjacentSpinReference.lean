module

public import Kpz.Profile.WaveAdjacentSpinInner
public import Kpz.Profile.WaveAdjacentSpinOuter
public import Kpz.Profile.WaveSchurHeights
public import Kpz.Profile.WaveAdjacentConvex

/-!
# The colour integral at the three arguments of the adjacent test

In the normalization of the Lax system, both the argument of the
integral and the resulting height are half their values in the spin
problem. We therefore use the integral at 0, 7/8 and 7/4.
-/

@[expose] public section

noncomputable section

namespace Kpz.Profile.Painleve

namespace AdjacentInner

theorem height {a : ℝ} (h : ReferenceIntegral 0 (7/8) a) :
    |a - 971908313542923/10^15| ≤ 11/10^14 := by
  have ht : Terminal (decoded last) := by
    constructor <;> norm_num [last,decoded,Six.map,unitScale,scale]
  have he := h.table (by norm_num) size checked (by norm_num [parameter])
    (by norm_num [offset,unitScale,scale]) ht (by decide +kernel)
  norm_num [last,decoded,Six.map,unitScale,scale] at he
  obtain ⟨h₁,h₂⟩ := abs_le.mp he
  exact abs_le.mpr ⟨by linarith only [h₁],by linarith only [h₂]⟩

end AdjacentInner

namespace AdjacentOuter

theorem height {a : ℝ} (h : ReferenceIntegral 0 (7/4) a) :
    |a - 1754042271925776/10^15| ≤ 11/10^14 := by
  have ht : Terminal (decoded last) := by
    constructor <;> norm_num [last,decoded,Six.map,unitScale,scale]
  have he := h.table (by norm_num) size checked (by norm_num [parameter])
    (by norm_num [offset,unitScale,scale]) ht (by decide +kernel)
  norm_num [last,decoded,Six.map,unitScale,scale] at he
  obtain ⟨h₁,h₂⟩ := abs_le.mp he
  exact abs_le.mpr ⟨by linarith only [h₁],by linarith only [h₂]⟩

end AdjacentOuter

end Kpz.Profile.Painleve

namespace Kpz.Profile.Adjacent.Spin

open Painleve UniformColour.Certificate.Reference

variable {C : ℝ → ℝ}

/-- Only the identification with the unweighted integral at the
three arguments is needed to evaluate the limiting colour ratio. -/
theorem colour_bounds
    (h₀ : ReferenceIntegral 0 0 (C 0/2))
    (h₁ : ReferenceIntegral 0 (7/8) (C (7/4)/2))
    (h₂ : ReferenceIntegral 0 (7/4) (C (7/2)/2)) :
    C 0 ≤ 1.245 ∧ C (7/4) < 1.95 ∧ C (7/2) < 3.52 ∧
    0.2472063 < ratio C (7/4) ∧ ratio C (7/4) < 0.2472064 := by
  obtain ⟨ha,hb⟩ := abs_le.mp (ColourZero.height h₀)
  obtain ⟨hc,hd⟩ := abs_le.mp (AdjacentInner.height h₁)
  obtain ⟨he,hf⟩ := abs_le.mp (AdjacentOuter.height h₂)
  rw [ratio,show (2:ℝ)*(7/4) = 7/2 by norm_num]
  refine ⟨by linarith only [hb],by linarith only [hd],by linarith only [hf],
    by linarith only [ha,hd,he],by linarith only [hb,hc,hf]⟩

theorem colour_nodes (h : ColourLaw C) :
    ReferenceIntegral 0 0 (C 0/2) ∧ ReferenceIntegral 0 (7/8) (C (7/4)/2) ∧
    ReferenceIntegral 0 (7/4) (C (7/2)/2) := by
  refine ⟨?_,?_,?_⟩
  · simpa using h 0 (by norm_num)
  · simpa only [show (2:ℝ)*(7/8) = 7/4 by norm_num] using h (7/8) (by norm_num)
  · simpa only [show (2:ℝ)*(7/4) = 7/2 by norm_num] using h (7/4) (by norm_num)

open Schur.Rectangle (colour colour_law)

/-- The ratio and the height bounds follow for the rectangle limit
itself, without an identification hypothesis. -/
theorem canonical_ratio :
    colour 0 ≤ 1.245 ∧ colour (7/4) < 1.95 ∧ colour (7/2) < 3.52 ∧
    0.2472063 < ratio colour (7/4) ∧ ratio colour (7/4) < 0.2472064 := by
  obtain ⟨ha,hb,hc⟩ := colour_nodes colour_law
  exact colour_bounds ha hb hc

end Kpz.Profile.Adjacent.Spin
