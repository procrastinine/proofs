import Kpz.Defs

/-!
# Current estimates for the zero-field transport laws

In the two bounds of un:eq:arcs the same exponent appears in the radius of
the small momentum interval and in the lower bound there. The upper bound
is uniform in momentum and can also be used at a zero of the coupling.
-/

namespace Kpz.ThermalTransport

/-- The upper bound of un:eq:arcs for the current mass in $[-w,w]$. -/
def UpperArc (Ψ : ℝ → ℝ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C w₀ : ℝ, 0 < C ∧ 0 < w₀ ∧
    ∀ k w : ℝ, 0 < w → w ≤ w₀ → Ψ k w ≤ C * w ^ ((2:ℝ)/3 - δ)

/-- The lower bound of un:eq:arcs inside the indicated momentum interval. -/
def LowerArc (Ψ : ℝ → ℝ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c w₀ : ℝ, 0 < c ∧ 0 < w₀ ∧
    ∀ k w : ℝ, 0 < w → w ≤ w₀ → |k| ≤ c * w ^ ((2:ℝ)/3 + 2*δ) →
      c * w ^ ((2:ℝ)/3 + 2*δ) ≤ Ψ k w

/-- The two estimates hold simultaneously for the same current. -/
structure Arcs (Ψ : ℝ → ℝ → ℝ) : Prop where
  upper : UpperArc Ψ
  lower : LowerArc Ψ

end Kpz.ThermalTransport
