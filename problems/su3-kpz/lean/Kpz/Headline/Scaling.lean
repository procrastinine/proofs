module

public import Kpz.Headline.Defs
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# A common scaling function for the open chains

The input to this statement is the finite matrix correlation defined
in `Defs`. In particular it does not require a thermodynamic state,
a spectrum of quasiparticles or a hydrodynamic equation.
-/

@[expose] public section

noncomputable section
open Real Matrix MeasureTheory Set Filter
open scoped Topology

namespace Kpz.Headline

/-- A single limiting correlation `c` works for every nonzero traceless
Hermitian probe in dimension `d`. Its cosine transform has a power error
on the scale `t = N^3`, `k = p / N^2`. The factor `p^2` in this bound
retains the curvature even at arbitrarily small momentum. Both the
curvature and all fractional spatial moments have strictly positive
asymptotic coefficients. -/
def CommonScaling : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    ∃ (c : ℝ → ℤ → ℝ) (G : ℝ → ℝ),
      (∀ q : Matrix (Fin d) (Fin d) ℂ, qᴴ = q → q ≠ 0 → trace q = 0 →
        ∀ (t : ℝ) (x : ℤ), Tendsto (fun L : ℕ => correlation q L t x) atTop (𝓝 (c t x : ℂ))) ∧
      Continuous G ∧ Function.Even G ∧ 0 < G 0 ∧ (∀ p : ℝ, |1-p^2*G p| ≤ 1) ∧
      (∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ᶠ N : ℝ in atTop, ∀ p : ℝ,
        |(∑' x : ℤ, cos (p/N^2*x) * c (N^3) x) - (1-p^2*G p)| ≤ p^2 * (C * N^(-a))) ∧
      (∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ᶠ t : ℝ in atTop,
        |(∑' x : ℤ, (x:ℝ)^2 * c t x) / t^(4/3:ℝ) - 2*G 0| ≤ C * t^(-a)) ∧
      (∀ ℓ : ℝ, 0 < ℓ → ℓ < 2 →
        let A := (∫ p in Ioi (0:ℝ), (1-(1-p^2*G p)) * |p|^(-1-ℓ)) /
                 (∫ p in Ioi (0:ℝ), (1-cos p) * |p|^(-1-ℓ))
        0 < A ∧ ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ᶠ t : ℝ in atTop,
          |(∑' x : ℤ, |(x:ℝ)|^ℓ * c t x) / t^(2*ℓ/3) - A| ≤ C * t^(-a))

end Kpz.Headline
