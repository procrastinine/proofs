import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The floor constant of a two-eigenvalue Lax family: statement

thm:lax-family replaces eq:floor of Part I by eq:lf-floor:
`m_1(k) ≥ 2|u|κγ_s D_k² / (W √(κ² + W(W-κ)D_k²))` with `W = u² + W_s` (first inequality), and
`m_1(k) ≥ b|k|^{3/2} - Ck²`, `b = (2/3)^{3/2} Γ√κ/σ²` (second inequality). The second inequality is
obtained from the first by the choice of `s` and `u` in the proof of thm:lax-family, using only (R8):
`W_s = σ²s² + O(s)`, `γ_s = Γs² + O(s)`.

`LfFloorLower` is this computation, with `D` in the role of `D_k`: for `0 < D ≤ D₀` there are
`s ≥ 1` and `u` for which the right side of the first inequality is at least
`b D^{3/2} - C'D²`. (Part I converts `D_k` to `|k|` with `|k| - |k|³/16 ≤ D_k ≤ |k|`.)
-/

noncomputable section

namespace Kpz.LaxFamily

/-- The right side of the first inequality of eq:lf-floor,
`2|u|κγ D² / (W √(κ² + W(W-κ)D²))` with `W = u² + W_s`. -/
def lfFloorRHS (κ Ws γ u D : ℝ) : ℝ :=
  2 * |u| * κ * γ * D ^ 2 /
    ((u ^ 2 + Ws) * Real.sqrt (κ ^ 2 + (u ^ 2 + Ws) * (u ^ 2 + Ws - κ) * D ^ 2))

/-- **eq:lf-floor, second inequality from the first** (proof of thm:lax-family). Let `κ, σ, Γ > 0`
and let `W_s > 0`, `γ_s` satisfy (R8) in the form `|W_s - σ²s²| ≤ Cs`, `|γ_s - Γs²| ≤ Cs` for
`s ≥ 1`. Then there are `D₀ > 0` and `C'` such that for every `0 < D ≤ D₀` some `s ≥ 1` and `u`
give `lfFloorRHS κ W_s γ_s u D ≥ b D^{3/2} - C'D²` with `b = (2/3)^{3/2} Γ√κ/σ²`. -/
def LfFloorLower : Prop :=
  ∀ (κ σ Γ C : ℝ) (W γ : ℕ → ℝ), 0 < κ → 0 < σ → 0 < Γ →
    (∀ s : ℕ, 1 ≤ s → 0 < W s ∧ |W s - σ ^ 2 * (s : ℝ) ^ 2| ≤ C * s ∧
      |γ s - Γ * (s : ℝ) ^ 2| ≤ C * s) →
    ∃ D₀ : ℝ, 0 < D₀ ∧ ∃ C' : ℝ, ∀ D : ℝ, 0 < D → D ≤ D₀ → ∃ s : ℕ, 1 ≤ s ∧ ∃ u : ℝ,
      (2 / 3 : ℝ) ^ ((3 : ℝ) / 2) * Γ * Real.sqrt κ / σ ^ 2 * D ^ ((3 : ℝ) / 2) - C' * D ^ 2
        ≤ lfFloorRHS κ (W s) (γ s) u D

end Kpz.LaxFamily
