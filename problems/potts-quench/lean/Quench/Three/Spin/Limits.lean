module

public import Quench.Three.Characters.VacuumCount

/-!
# Two-spin limiting spectra in both quantizations

The table indexed by a pair of joint quantum labels is a sum of
squared matrix elements. Label energies are measured above the
finite-volume vacuum in the limit. Exchanging the two directions of
a torus therefore includes the ratio of the two vacuum factors.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic

open Real Modular

abbrev Weights := Label × Label → ℝ

def energy (a : Label) := (a.rate + 2*π/15)/(2*π)

def kernel (s t θ : ℂ) (p : Label × Label) :=
  Complex.exp (-s * energy p.1 - t * energy p.2 +
    θ * Complex.I * ((p.1.spin:ℂ) - p.2.spin))

def series (w : Weights) (s t θ : ℂ) :=
  ∑' p, (w p:ℂ) * kernel s t θ p

def damping (w : Weights) (a : ℝ) (p : Label × Label) :=
  w p * exp (-a * (energy p.1 + energy p.2))

/-- Table zero describes the original circumference. Table j describes
a circumference larger by the factor j+1, with the same spin
normalization. The damping bounds retain the dependence on this ratio. -/
structure Control (w : ℕ → Weights) (u : ℝ) : Prop where
  nonneg : ∀ j p, 0 ≤ w j p
  symmetric : ∀ j a b, w j (a,b) = w j (b,a)
  neutral : ∀ a : Label, a.family = 0 ∨ a.family = 1 → w 0 (origin,a) = 0
  vacuum : ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 1 ≤ H →
    ∀ s : Finset Label, (∀ a ∈ s, energy a ≤ H) →
      ∑ a ∈ s, w 0 (origin,a) ≤ C * (1+H)^u
  damped : ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ,
    Summable (damping (w j) (a/(j+1))) ∧
      (∑' p, damping (w j) (a/(j+1)) p) ≤ C * exp (C*j)
  exchange : ∀ (j : ℕ) (r θ σ : ℝ), 0 < r → r < 2*π*(j+1) →
    0 < θ → θ < 2*π → σ = 1 ∨ σ = -1 →
      series (w 0) (↑(2*π*(j+1)-r:ℝ)) r θ =
        ↑(exp ((2*π/15) * (1/(j+1) - (j+1)))) *
          series (w j) (↑((2*π-θ)/(j+1):ℝ)) (↑(θ/(j+1):ℝ)) (↑(σ*r/(j+1):ℝ))

end Quench.Potts.Three.Magnetic
