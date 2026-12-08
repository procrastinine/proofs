import Kpz.LaxChain.Interface

/-!
# Interface for kz:sec at zero wavevector (the lower bounds)

`ChainZero c H` extends `Chain c H` by two statements of the manuscript at `k = 0` and the
time-reversal symmetry of `c_t`, used only
for the lower bound on the second moment (kz:thm:two-sided(ii)) and the infinite diffusion
constant (thm:superlinear). The earlier theorems take a `Chain` and do not see these fields.

* `kernT t ω = κ_t(ω) = 2(1 - cos ωt)/ω²`, `κ_t(0) = t²` (kz:eq:kernel).
-/

noncomputable section

open MeasureTheory

namespace Kpz.ZeroMomentum

/-- `κ_t(ω) = 2(1 - cos ωt)/ω²` for `ω ≠ 0`, `κ_t(0) = t²` (sec:early-clocks; named `κ_t` in the introduction of kz:sec). -/
def kernT (t ω : ℝ) : ℝ := if ω = 0 then t ^ 2 else 2 * (1 - Real.cos (ω * t)) / ω ^ 2

/-- A chain with the two zero-wavevector inputs of kz:sec. -/
structure ChainZero (c : Consts) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] extends Chain c H where
  /-- kz:lem:row, kz:eq:row, at `k = 0` and `u = (s+1)/2`:
  `2|u|γ_s/W² ≤ √((1+λ)γ_s/W) Ψ_0(h)^{1/2} + |1-λ| R̄_0(h)` with `W = u² + (s+1)²/4`,
  `λ = 1 - 1/W`, `Ψ_0(h) = I_0([-h,h])`, `R̄_0(h) = ∫_{|ω|≥h} |ω|⁻¹ dI_0` (introduction of kz:sec). -/
  row0 : ∀ (s : ℕ) (h : ℝ), 1 ≤ s → 0 < h →
    2 * |((s : ℝ) + 1) / 2| * gam c.d s / Wu s (((s : ℝ) + 1) / 2) ^ 2 ≤
      Real.sqrt ((1 + (1 - 1 / Wu s (((s : ℝ) + 1) / 2))) * gam c.d s / Wu s (((s : ℝ) + 1) / 2))
          * Real.sqrt ((I 0 (Set.Icc (-h) h)).toReal)
        + |1 - (1 - 1 / Wu s (((s : ℝ) + 1) / 2))| * ∫ ω in {ω : ℝ | h ≤ |ω|}, |ω|⁻¹ ∂(I 0)
  /-- eq:X2-current-measure (in the proof of thm:clocks-single, `t ≥ 0`):
  `X₂(t) = Σ_x x² c_t(x) = ∫ κ_t dI_0`. -/
  X2_formula : ∀ t : ℝ, 0 ≤ t → ∑' x : ℤ, (x : ℝ) ^ 2 * ct t x = ∫ ω, kernT t ω ∂(I 0)
  /-- lem:symmetries: `c_{-t}(x) = c_t(x)`. -/
  ct_neg : ∀ (t : ℝ) (x : ℤ), ct (-t) x = ct t x

end Kpz.ZeroMomentum
