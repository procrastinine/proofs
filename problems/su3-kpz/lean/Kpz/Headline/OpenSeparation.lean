import Kpz.Headline.LateTime
import Kpz.Headline.TraceResponse
import Kpz.Profile.WaveMomentumExclusion

/-!
# Testing the open chain without assuming a scaling law

The thermodynamic limit and the bound by one come from the normalized traces
of finite permutation chains. The link to the cut requires only the translates
of one wave packet, observed at the rescaled time. No rate of convergence or
limit for an individual frequency is assumed.
-/

noncomputable section

open Filter Set MeasureTheory Matrix
open scoped Topology

namespace Kpz.Headline

open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate
open Kpz.Profile.UniformColour.Certificate.Reference

variable {d : ℕ} {q : Matrix (Fin d) (Fin d) ℂ} {f w : ℝ → ℝ}
  {S : ℕ → Type*} [∀ n, MeasurableSpace (S n)]
  {D : ∀ n, Cut (S n)} {Z : ℝ → ℝ → ℝ} {P : Clock.Packet (S d)}

/-- At all sufficiently late times, every finite interval of the indicated
radius distinguishes all widths. Both the width and the radius may vary
with time. -/
theorem Excludes.finite (h : Excludes q w) (hd : 2 ≤ d)
    (hh : qᴴ = q) (hn : q ≠ 0) (ht : trace q = 0) :
    ∀ᶠ N : ℝ in atTop, ∀ n : ℕ, 128*N^3 ≤ n → BandGap (finiteRescaled q n N) w := by
  obtain ⟨c,hc⟩ := h.1
  filter_upwards [(h.2 c hc).1,hc.finite_rescaled hd hh hn ht
    (show (0:ℝ) < 1/10^9 by norm_num)] with N hgap hN
  intro n hNn
  exact hgap.transfer fun k _ => hN n hNn k

theorem open_separation (hd : 10 ^ 250 ≤ d)
    (hh : qᴴ = q) (hn : q ≠ 0) (ht : trace q = 0)
    (hF : Shape f) (hf : ∀ y, 0 ≤ f y) (hc : ColourLaw (potential f 1))
    (hW : Shape w) (hw : ∀ y, 0 ≤ w y) (hk : KpzLaw w)
    (he : Effective D Z)
    (hz : ∀ x ∈ Icc (0:ℝ) 1.8, Tendsto (fun u => Z u x) (𝓝[>] 0) (𝓝 (potential f 1 x)))
    (hp : D d = P.toCut)
    (htest : ∀ c, Thermodynamic q c → P.OneTime (rescaled c)) :
    Excludes q w := by
  have hdim : Large d := Threshold.of_nat hd
  have hd' : 2 ≤ d := by exact_mod_cast (show (2:ℝ) ≤ d by linarith only [hdim.ten])
  have : NeZero d := ⟨by omega⟩
  refine ⟨⟨_,thermodynamic_ct hh⟩,?_⟩
  intro c hc'
  have hm : ∀ᶠ N in atTop, Measurable (rescaled c N) := .of_forall (measurable_rescaled c)
  have hu : ∀ᶠ N in atTop, ∀ k, |rescaled c N k| ≤ 1 :=
    .of_forall (hc'.abs_rescaled_le_one hd' hh hn ht)
  have hpacket := htest c hc'
  refine ⟨late_time_separation hd hF hf hc hW hw hk he hz hp hpacket hm
    (.of_forall (rescaled_even c)) hu,?_⟩
  obtain ⟨ha,hb,hr,hw₀,hwr⟩ := inputs hF hf hc hW hw hk
  have hB : ∀ᶠ N : ℝ in atTop, ∀ k, |rescaled c N k| ≤ 1+0*k^2 := by
    simpa only [zero_mul,add_zero] using hu
  intro a ha' hconv
  apply he.no_cosine_ae hdim hF hf ha hb hr hW hw hw₀ hwr hz hp hpacket hm hB a ha'
  exact hconv.filter_mono (withDensity_absolutelyContinuous _ _).ae_le

end Kpz.Headline
