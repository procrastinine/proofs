import Kpz.Headline.TraceTimed
import Kpz.Headline.TraceWindowPrice
import Kpz.Headline.TraceErrorComparison

/-!
# The first time step for every physical cut
-/

noncomputable section

open Real Filter Set Matrix MeasureTheory ProbabilityTheory

namespace Kpz.Headline.Static.Family

open Kpz.Profile Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate

variable {B : Family}

theorem Timed.first_step (h : B.Timed) (d : ℕ) (hd : Large d) :
    Clock.FirstStep (B.D d) d := by
  have hn := dimension hd
  let : NeZero d := ⟨by omega⟩
  let : NeZero (d-1) := ⟨by omega⟩
  have hd' : 10^250 ≤ d := by
    have he : (10:ℝ)^250 ≤ d := by
      simpa using hd.power 250 (a := 1) (by norm_num) (by norm_num)
    exact_mod_cast he
  have H := B.model d hn
  obtain ⟨G,hG,hs,ht⟩ := h d hn
  obtain ⟨S,hS,_,κ,hκ,J,hJ,_⟩ := B.realized d hn
  let A := J.continuation H.hermitian H.traceless
  obtain ⟨hh,hu,_⟩ := hd.fine
  obtain ⟨hM,hm,hc⟩ := Clock.test_range hd
  have he : Comparison.ErrorScales A.realRows (Clock.testCost d) (fineStep d)
      (Clock.testBand d) := by
    intro e he he'
    exact ⟨(2*d/e)^80000,le_rfl,Comparison.physical_errors A hJ H.traceless hd' he
      (he'.trans hu) le_rfl (Comparison.window_size hd he he')
      (Comparison.comparison_resolution hd he he')⟩
  intro x hx
  exact (Comparison.first_comparison_of_errors H hG hs ht A.realRows hd' hc hh hu
    hM hm hx he).trans (Clock.test_price hd)

end Kpz.Headline.Static.Family
