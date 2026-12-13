module

public import Kpz.Headline.Distinct
public import Kpz.Profile.WaveReferenceTest
public import Kpz.Profile.WaveReferenceBand
public import Kpz.Profile.WaveMomentumBand
public import Kpz.Profile.WaveMomentumPositive

/-!
# Separating the rescaled correlation from every stationary width

The transport theorem supplies the infinite-volume correlation and its
limit. Its connection with the cut process is needed only after averaging
the wave at a single time against a fixed packet and its spatial translates.
All hypotheses on the two reference densities concern the limiting colour
curve and stationary KPZ separately.
-/

@[expose] public section

noncomputable section

open Real Set Filter Matrix
open scoped Topology

namespace Kpz.Headline

open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate
open Kpz.Profile.UniformColour.Certificate.Reference

variable {d : ℕ} {q : Matrix (Fin d) (Fin d) ℂ} {f w : ℝ → ℝ}
  {S : ℕ → Type*} [∀ n, MeasurableSpace (S n)]
  {D : ∀ n, Cut (S n)} {Z : ℝ → ℝ → ℝ} {P : Clock.Packet (S d)}

/-- At every fixed dimension at least 10²⁵⁰ the gap is uniform in
the trial width. The width may be chosen anew at each time. -/
theorem stationary_separation (h : CommonScaling) (hd : 10 ^ 250 ≤ d)
    (hh : qᴴ = q) (hn : q ≠ 0) (ht : trace q = 0)
    (hF : Shape f) (hf : ∀ y, 0 ≤ f y) (hc : ColourLaw (potential f 1))
    (hW : Shape w) (hw : ∀ y, 0 ≤ w y) (hk : KpzLaw w)
    (he : Effective D Z)
    (hz : ∀ x ∈ Icc (0:ℝ) 1.8, Tendsto (fun u => Z u x) (𝓝[>] 0) (𝓝 (potential f 1 x)))
    (hp : D d = P.toCut)
    (htest : ∀ c, Thermodynamic q c → P.OneTime (rescaled c)) :
    Distinct q w := by
  have hdim : Large d := Threshold.of_nat hd
  have hd' : 2 ≤ d := by exact_mod_cast (show (2:ℝ) ≤ d by linarith only [hdim.ten])
  obtain ⟨c,F,hc',hcont,heven,hbound,hlim,huniform,hmajor⟩ := h.transform hd' hh hn ht
  have hm : ∀ᶠ N in atTop, Measurable (rescaled c N) := .of_forall (measurable_rescaled c)
  have hB : ∀ᶠ N : ℝ in atTop, ∀ k, |rescaled c N k| ≤ 1+1*k^2 := by
    simpa only [one_mul] using hmajor
  have hpacket := htest c hc'
  obtain ⟨ha,hb,hr,hw₀,hwr⟩ := inputs hF hf hc hW hw hk
  have hi := he.short_heights hdim hF hf ha hb hz
  have hs := Clock.positive (he.measurable d hdim) (he.finite d hdim)
    (he.scale d hdim) (he.cost d hdim) 2001 Grid.point
  apply distinct_of_margin hc' hlim huniform
  intro a ha'
  by_contra! hbad
  apply reject_increments ha hb hr hW hw hw₀ hwr (hk.four hW hw).2.le (.of_interval ha hb hi) hs ha'
  rw [hp]
  exact hpacket.band hm hB (hp ▸ he.finite d hdim) (hp ▸ he.scale d hdim)
    (hp ▸ he.cost d hdim) hcont.measurable hbound hlim hW hw (integrable_of_height hw₀)
    (by norm_num : (0:ℝ) < 1/10^12) (by norm_num : (0:ℝ) < 10^5)
    (by norm_num : (0:ℝ) ≤ 101/10^9) (symmetric_band heven hbad)

end Kpz.Headline
