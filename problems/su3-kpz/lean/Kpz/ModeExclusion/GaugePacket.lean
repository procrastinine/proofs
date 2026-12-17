import Kpz.Profile.WaveMomentumTent
import Kpz.Profile.WaveLimits

/-!
# Smeared spin response on a short arc

Split a spatial interval of length R² into j equal cells. Translating
the relative origin by 4s measures a quadratic form in the modulating
coefficients. Its increments on a short interval will be controlled
uniformly in the number of cells and in the modulation.
-/

noncomputable section
open Real MeasureTheory Filter Set Topology Kpz.Transport Kpz.Profile
open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate.Clock
namespace Kpz.Profile.Gauge

def spinTest (G : ℝ → ℝ) (R s : ℝ) {j : ℕ} (u : Fin j → ℝ) :=
  ∑ i, ∑ l, (u i/R)*(u l/R) *
    cosineIncrement (fun p => cos ((((l:ℝ)-i)*(R^2/j)+4*s)*p)*response G p) (R^2/j)

def ShortArc (G : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {j : ℕ} [NeZero j], ∀ (u : Fin j → ℝ), (∀ i, |u i| ≤ 1) →
    ∀ {R h : ℝ}, 1 ≤ R → h ∈ Icc (0:ℝ) 1 → |spinTest G R h u - spinTest G R 0 u| ≤ C*R*h

end Kpz.Profile.Gauge

