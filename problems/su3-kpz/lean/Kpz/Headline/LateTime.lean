module

public import Kpz.Headline.Separation
public import Kpz.Profile.WaveMomentumWeak

/-!
# Exclusion from one averaged observation at each time

The proof uses the large-time integral of the rescaled response against
one packet and its spatial translates. It works even if the response
has no pointwise scaling limit. Only the integrals at two fixed
spatial differences are needed to exclude all choices of width.
-/

@[expose] public section

noncomputable section

open Real Set Filter Matrix
open scoped Topology

namespace Kpz.Headline

open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate
open Kpz.Profile.UniformColour.Certificate.Reference

variable {d : ℕ} {f w : ℝ → ℝ} {S : ℕ → Type*} [∀ n, MeasurableSpace (S n)]
  {D : ∀ n, Cut (S n)} {Z : ℝ → ℝ → ℝ} {P : Clock.Packet (S d)}

/-- No rate, uniformity or pointwise convergence of the waves is assumed. -/
theorem late_time_separation (hd : 10 ^ 250 ≤ d)
    (hF : Shape f) (hf : ∀ y, 0 ≤ f y) (hc : ColourLaw (potential f 1))
    (hW : Shape w) (hw : ∀ y, 0 ≤ w y) (hk : KpzLaw w)
    (he : Effective D Z)
    (hz : ∀ x ∈ Icc (0:ℝ) 1.8, Tendsto (fun u => Z u x) (𝓝[>] 0) (𝓝 (potential f 1 x)))
    (hp : D d = P.toCut) {M : ℝ → ℝ → ℝ} (ht : P.OneTime M)
    (hm : ∀ᶠ N in atTop, Measurable (M N)) (hs : ∀ᶠ N in atTop, Function.Even (M N))
    (hb : ∀ᶠ N in atTop, ∀ k, |M N k| ≤ 1) :
    ∀ᶠ N : ℝ in atTop, BandGap (M N) w (101/10^9) := by
  have hdim : Large d := Threshold.of_nat hd
  have hfin : P.toCut.Finite := hp ▸ he.finite d hdim
  have hscale : ScaleLaw P.toCut := hp ▸ he.scale d hdim
  have hcost : Clock.UnitCost P.toCut := hp ▸ he.cost d hdim
  obtain ⟨ha,hb',hr,hw₀,hwr⟩ := inputs hF hf hc hW hw hk
  have hi := he.short_heights hdim hF hf ha hb' hz
  rw [hp] at hi
  have hsum := Clock.positive P.momentum hfin hscale hcost 2001 Grid.point
  have hsep := reject_eventually ha hb' hr hW hw hw₀ hwr (hk.four hW hw).2.le
    (.of_interval ha hb' hi) hsum
    (U := fun N => P.increment (M N)) (ht.weak hm hb hfin hscale hcost)
  filter_upwards [hm,hs,hb,hsep] with N hm' hs' hbN heN
  intro a ha'
  by_contra! hbad
  exact heN a ha' (ht.band_increment hscale hcost hm' hbN hW hw (integrable_of_height hw₀)
    (by norm_num : (0:ℝ) < 1/10^12) (by norm_num : (0:ℝ) < 10^5)
    (by norm_num : (0:ℝ) ≤ 101/10^9) (symmetric_band hs' hbad))

end Kpz.Headline
