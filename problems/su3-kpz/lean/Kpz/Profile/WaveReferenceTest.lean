module

public import Kpz.Profile.WaveUniformSeparation
public import Kpz.Profile.WaveReferenceRatio

/-!
# Comparing a fixed number of colours with stationary KPZ

The comparison uses the cut estimates, a qualitative limit for the
rectangles, and the differential equations for the reference integrals.
The normalized ratios and the errors at the two points are conclusions.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate

open Reference

variable {S : ℕ → Type*} [∀ d, MeasurableSpace (S d)]
  {D : ∀ d, Cut (S d)} {Z : ℝ → ℝ → ℝ} {d : ℕ}
  {f w : ℝ → ℝ}

/-- The normalized height measurements used to distinguish the two shapes. -/
theorem Reference.inputs (hF : Shape f) (hf : ∀ y, 0 ≤ f y) (hc : ColourLaw (potential f 1))
    (hW : Shape w) (hw : ∀ y, 0 ≤ w y) (hk : KpzLaw w) :
    1.24477 ≤ potential f 1 0 ∧ potential f 1 0 ≤ 1.245 ∧
    normalized (potential f 1) ≤ 0.157275766 ∧
    0 < potential w 1 0 ∧ 0.159887609 ≤ normalized (potential w 1) :=
  ⟨by linarith only [hc.origin.1], by linarith only [hc.origin.2],
   (hc.ratio (hF.potential_lipschitz hf
     (integrable_of_height (by linarith only [hc.origin.1])) 1)).2.trans (by norm_num),
   by linarith only [hk.origin.1],
   (hk.ratio hW hw).1.le⟩

/-- Above the threshold, one pair of points tests all possible dilations.
The scale of the second point is set by the limiting colour curve. -/
theorem Effective.reference_gap (h : Effective D Z) (hd : 10 ^ 250 ≤ d)
    (hF : Shape f) (hf : ∀ y, 0 ≤ f y) (hc : ColourLaw (potential f 1))
    (hW : Shape w) (hw : ∀ y, 0 ≤ w y) (hk : KpzLaw w)
    (hz : ∀ x ∈ Icc (0:ℝ) 1.8, Tendsto (fun u => Z u x) (𝓝[>] 0) (𝓝 (potential f 1 x))) :
    (∀ x ∈ Icc (0:ℝ) 1.8, |(D d).limitNorm x^2 - potential f 1 x| ≤ 0.00155) ∧
    (∀ a : ℝ, 0 < a →
      0.000151 < |(D d).limitNorm 0^2 - potential w a 0| +
        |(D d).limitNorm (7*potential f 1 0/5)^2 - potential w a (7*potential f 1 0/5)|) ∧
    (∀ a : ℝ, 0 < a → ¬ ∀ x, (D d).limitNorm x^2 = potential w a x) := by
  obtain ⟨hl,hu,hv,hp,hq⟩ := inputs hF hf hc hW hw hk
  have hdim := Threshold.of_nat hd
  exact ⟨h.short_heights hdim hF hf hl hu hz,
    h.gap hdim hF hf hl hu hv hW hw hp hq hz,
    h.exclusion hdim hF hf hl hu hv hW hw hp hq hz⟩

end Kpz.Profile.UniformColour.Certificate
