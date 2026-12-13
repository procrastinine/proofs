module

public import Kpz.Profile.WaveMomentumSpatial
public import Kpz.Profile.WaveUniformSeparation

/-!
# Excluding all dilations by a single time test

The comparison of two spatial heights rules out even almost-everywhere
convergence of a microscopic cosine transform to any positive dilation
of the proposed profile. The tested packet involves one physical time
at each scale. The other inputs concern the cut measurements and the two
reference shapes.
-/

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate.Effective

variable {S : ℕ → Type*} [∀ d, MeasurableSpace (S d)]
  {D : ∀ d, Cut (S d)} {Z : ℝ → ℝ → ℝ} {d : ℕ}
  {f w : ℝ → ℝ} {M : ℝ → ℝ → ℝ} {C : ℝ} {P : Clock.Packet (S d)}

variable (h : Effective D Z) (hd : Large (d:ℝ))
  (hF : Shape f) (hf : ∀ y, 0 ≤ f y)
  (ha : 1.24477 ≤ potential f 1 0) (hb : potential f 1 0 ≤ 1.245)
  (hc : normalized (potential f 1) ≤ 0.157275766)
  (hW : Shape w) (hw : ∀ y, 0 ≤ w y)
  (hk : 0 < potential w 1 0) (hl : 0.159887609 ≤ normalized (potential w 1))
  (hz : ∀ x ∈ Icc (0:ℝ) 1.8, Tendsto (fun u => Z u x) (𝓝[>] 0) (𝓝 (potential f 1 x)))
  (he : D d = P.toCut) (ht : P.OneTime M)
  (hM : ∀ᶠ N in atTop, Measurable (M N))
  (hB : ∀ᶠ N in atTop, ∀ k, |M N k| ≤ 1+C*k^2)

include h hd hF hf ha hb hc hW hw hk hl hz he ht hM hB

theorem no_cosine_ae (a : ℝ) (hp : 0 < a) :
    ¬ ∀ᵐ k ∂Clock.packetMeasure,
      Tendsto (fun N => M N k) atTop (𝓝 (cosine w (a*k))) := by
  intro hs
  apply h.exclusion hd hF hf ha hb hc hW hw hk hl hz a hp
  rw [he]
  exact ht.height hM hB hW hw (integrable_of_height hk) hs
    (he ▸ h.finite d hd) (he ▸ h.scale d hd) (he ▸ h.cost d hd)

theorem no_cosine (a : ℝ) (hp : 0 < a) :
    ¬ ∀ k, Tendsto (fun N => M N k) atTop (𝓝 (cosine w (a*k))) := by
  intro hs
  exact h.no_cosine_ae hd hF hf ha hb hc hW hw hk hl hz he ht hM hB a hp (.of_forall hs)

end Kpz.Profile.UniformColour.Certificate.Effective
