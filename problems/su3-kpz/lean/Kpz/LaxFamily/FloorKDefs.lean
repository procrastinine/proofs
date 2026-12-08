import Kpz.LaxFamily.FloorDefs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The floor constant of a two-eigenvalue Lax family in terms of the wavevector: statement

The second inequality of eq:lf-floor in the manuscript's form
`m_1(k) ≥ b|k|^{3/2} - Ck²`: the right side of the first inequality, evaluated at
`D_k = |1 - e^{ik}| = 2|sin(k/2)|` (def:SI), is at least `b|k|^{3/2} - Ck²` for a suitable row
`s ≥ 1` and rapidity `u`, for all small `k ≠ 0`. This is `LfFloorLower` combined with
`|k| - |k|³/24 ≤ D_k ≤ |k|`.
-/

noncomputable section

namespace Kpz.LaxFamily

/-- **eq:lf-floor, second inequality, in terms of `k`** (proof of thm:lax-family). Under (R8)
in the form `|W_s - σ²s²| ≤ Cs`, `|γ_s - Γs²| ≤ Cs` (`s ≥ 1`), there are `k₀ > 0` and `C'` such
that for every `0 < |k| ≤ k₀` some `s ≥ 1` and `u` give
`lfFloorRHS κ W_s γ_s u D_k ≥ b|k|^{3/2} - C'k²`, `D_k = 2|sin(k/2)|`, `b = (2/3)^{3/2} Γ√κ/σ²`. -/
def LfFloorLowerK : Prop :=
  ∀ (κ σ Γ C : ℝ) (W γ : ℕ → ℝ), 0 < κ → 0 < σ → 0 < Γ →
    (∀ s : ℕ, 1 ≤ s → 0 < W s ∧ |W s - σ ^ 2 * (s : ℝ) ^ 2| ≤ C * s ∧
      |γ s - Γ * (s : ℝ) ^ 2| ≤ C * s) →
    ∃ k₀ : ℝ, 0 < k₀ ∧ ∃ C' : ℝ, ∀ k : ℝ, k ≠ 0 → |k| ≤ k₀ → ∃ s : ℕ, 1 ≤ s ∧ ∃ u : ℝ,
      (2 / 3 : ℝ) ^ ((3 : ℝ) / 2) * Γ * Real.sqrt κ / σ ^ 2 * |k| ^ ((3 : ℝ) / 2) - C' * k ^ 2
        ≤ lfFloorRHS κ (W s) (γ s) u (2 * |Real.sin (k / 2)|)

end Kpz.LaxFamily
