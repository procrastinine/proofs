import Kpz.Headline.TraceScaling
import Kpz.Headline.TwoMeasurements
import Kpz.Profile.WaveMomentumGreenLaw

/-!
# Identifying the two measurements from static Green data

The normalized spatial transform and a pair of classical list costs
can be compared through a common scalar limit. The band estimate on
the smoothed time generator then identifies that scalar with the excess
of the cut above the initial height. Only the two indicated offsets
are used in the comparison with a trial profile.
-/

noncomputable section

open Real Matrix Filter MeasureTheory
open scoped Topology

namespace Kpz.Headline

open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate
open Kpz.Profile.UniformColour.Certificate.Reference

variable {d : ℕ} {q : Matrix (Fin d) (Fin d) ℂ} {c : ℝ → ℤ → ℝ}
    {G C w : ℝ → ℝ} {Ψ : ℝ → ℝ → ℝ → ℝ} {a B x : ℝ}

theorem Thermodynamic.green_limit {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω}
    {H : Clock.Data D d} (h : Thermodynamic q c) (hd : 2 ≤ d)
    (hh : qᴴ = q) (hn : q ≠ 0) (ht : trace q = 0)
    (hm : Measurable G) (hb : ∀ p, |1-p^2*G p| ≤ 1) (ha : 0 < a) (hB : 0 < B)
    (he : ∀ᶠ N : ℝ in atTop, ∀ p, |rescaled c N p - (1-p^2*G p)| ≤ p^2*(B*N^(-a)))
    (hl : Tendsto (fun e => 2*(Ψ e (-x) 1 - Ψ e (-x) 0)) (𝓝[>] 0)
      (𝓝 ((∫ p, cos (x*p)*G p) / π)))
    (hf : D.Finite) (hp : ∀ t, Measurable (D.p t)) (hs : ScaleLaw D)
    (hu : Clock.UnitCost D) (hg : H.Green Ψ x) :
    Tendsto (fun N => height c N x) atTop (𝓝 (D.limitNorm x^2)) := by
  have h₀ : 0 < d := by omega
  rw [← hg.profile (by exact_mod_cast h₀) hf hp hs hu hl]
  exact h.height_tendsto hd hh hn ht hm hb ha hB he x

variable {S : ℕ → Type*} [∀ m, MeasurableSpace (S m)]
  {D : ∀ m, Cut (S m)} {Z : ℝ → ℝ → ℝ}

/-- The input about the list law concerns static observations at one
colour number. The remaining dimensions enter only through the comparison
of the cuts. -/
theorem green_separation (hd : 10 ^ 250 ≤ d)
    (hh : qᴴ = q) (hn : q ≠ 0) (ht : trace q = 0)
    (hr : ReferenceHeights C w) (hi : 0 ≤ C (7*C 0/5)) (he : Effective D Z)
    (hz : ∀ y, y = 0 ∨ y = 7*C 0/5 →
      Tendsto (fun u => Z u y) (𝓝[>] 0) (𝓝 (C y)))
    (h : Thermodynamic q c)
    (hm : Measurable G) (hb : ∀ p, |1-p^2*G p| ≤ 1) (ha : 0 < a) (hB : 0 < B)
    (hR : ∀ᶠ N : ℝ in atTop, ∀ p, |rescaled c N p - (1-p^2*G p)| ≤ p^2*(B*N^(-a)))
    (hl : ∀ y : ℝ, y = 0 ∨ y = 7*C 0/5 →
      Tendsto (fun e => 2*(Ψ e (-y) 1 - Ψ e (-y) 0)) (𝓝[>] 0)
        (𝓝 ((∫ p, cos (y*p)*G p) / π)))
    (hg : ∀ y : ℝ, y = 0 ∨ y = 7*C 0/5 →
      ∃ H : Clock.Data (D d) d, Nonempty (H.Green Ψ y)) :
    Excludes q w := by
  have hdim : Large d := Threshold.of_nat hd
  have hd' : 2 ≤ d := by exact_mod_cast (show (2:ℝ) ≤ d by linarith only [hdim.ten])
  apply measured_separation hd hh hn ht hr hi he hz
  intro c' h' y hy
  obtain ⟨H,⟨hgreen⟩⟩ := hg _ hy
  rw [h'.unique h]
  exact h.green_limit hd' hh hn ht hm hb ha hB hR (hl _ hy)
    (he.finite d hdim) (he.measurable d hdim) (he.scale d hdim)
    (he.cost d hdim) hgreen

end Kpz.Headline
