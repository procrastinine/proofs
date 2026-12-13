import Kpz.Headline.TraceGreen
import Kpz.Profile.SharpPhysical

/-!
# Two static tests of the exchange profile

The profile theorem gives the response estimate and the classical limit
at either spatial offset. Identifying the static list integral with the
cut at those offsets then suffices for the finite and thermodynamic
separations.
-/

noncomputable section

open Real Matrix Filter MeasureTheory
open scoped Topology

namespace Kpz.Headline

open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate
open Kpz.Profile.UniformColour.Certificate.Reference

variable {d : ℕ} [NeZero d] [NeZero (d-1)] {q : Matrix (Fin d) (Fin d) ℂ}
    {C w : ℝ → ℝ} {S : ℕ → Type*} [∀ m, MeasurableSpace (S m)]
    {D : ∀ m, Cut (S m)} {Z : ℝ → ℝ → ℝ}

theorem exchange_green_separation (hd : 10 ^ 250 ≤ d)
    (hh : qᴴ = q) (hn : q ≠ 0) (ht : trace q = 0)
    (hr : ReferenceHeights C w) (hi : 0 ≤ C (7*C 0/5)) (he : Effective D Z)
    (hz : ∀ y, y = 0 ∨ y = 7*C 0/5 →
      Tendsto (fun u => Z u y) (𝓝[>] 0) (𝓝 (C y)))
    (hg : ∀ y : ℝ, y = 0 ∨ y = 7*C 0/5 →
      ∃ H : Clock.Data (D d) d, Nonempty (H.Green
        (Kpz.Profile.classicalPhase (Kpz.Profile.Cut.normalizedProbe q)
          Kpz.Profile.Scatter.Cell.smoothCutoff) y)) :
    Excludes q w ∧
      ∀ᶠ N : ℝ in atTop, ∀ n : ℕ, 128*N^3 ≤ n → BandGap (finiteRescaled q n N) w := by
  have hdim : Large d := Threshold.of_nat hd
  have hd' : 2 ≤ d := by exact_mod_cast (show (2:ℝ) ≤ d by linarith only [hdim.ten])
  obtain ⟨_,G,_,h,_,_,_,_,_,_,_,hΓ⟩ := Kpz.Profile.exchange_profile hd' hh hn ht
  obtain ⟨a,B,ha,hB,hR⟩ := h.response_rate hd' hh hn ht
  have hgap : Excludes q w := by
    refine green_separation hd hh hn ht hr hi he hz (thermodynamic_ct hh)
      h.continuous.measurable (h.response_bounds hd' hh hn ht) ha hB hR ?_ hg
    intro x _
    simpa only [Kpz.Profile.gamma_eq,neg_mul,Real.cos_neg] using (hΓ (-x)).2
  exact ⟨hgap,hgap.finite hd' hh hn ht⟩

end Kpz.Headline
