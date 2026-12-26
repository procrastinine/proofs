import Kpz.ZeroMomentum.Swap

/-! The rapidity-row inequality at every real momentum, for the concrete permutation
chain. The closed spectral cuts are upper semicontinuous under weak convergence. -/

noncomputable section
open Filter Topology Matrix MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal BoundedContinuousFunction
namespace Kpz.Transport

open Kpz.Fibre Kpz.Rows Kpz.Setting Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

/-- Current spectral weight in a closed interval around the origin. -/
def psi (μ : Measure ℝ) (h : ℝ) := (μ (Set.Icc (-h) h)).toReal

/-- Inverse-frequency moment over the closed complementary tail. -/
def rbar (μ : Measure ℝ) (h : ℝ) := ∫ ω in {ω : ℝ | h ≤ |ω|}, |ω|⁻¹ ∂μ

/-- The rapidity-row inequality, including the zeros of the momentum dispersion. -/
theorem momentum_row (hd : 2 ≤ d) (hqH : qᴴ = q) (hq0 : q ≠ 0)
    (hq : trace q = 0) (k : ℝ) {s : ℕ} (hs : 1 ≤ s) (u : ℝ) {h : ℝ} (hh : 0 < h) :
    2 * |u| * gam d s / Wu s u ^ 2 ≤
      Real.sqrt ((1 + (1 - 1 / Wu s u)) * gam d s / Wu s u)
          * Real.sqrt (psi (Ik q k) h)
        + ‖1 - ((1 - 1 / Wu s u : ℝ) : ℂ) * Complex.exp (-(k : ℂ) * Complex.I)‖
          * rbar (Ik q k) h := by
  simpa only [psi, rbar] using row_at hd hqH hq0 hq k hs u hh

end Kpz.Transport
