module

public import Kpz.Profile.WaveSquareComparison
public import Kpz.Profile.WaveSchurRepresentation
public import Kpz.Profile.WaveSchurReadout

/-!
# Identification of the reference measurement

The finite-colour problem is formulated on Laurent modes. The
canonical Schur solution supplies the comparison on exactly this
space, and the curvature reads the spread of its half-line coefficients.
-/

@[expose] public section

noncomputable section

namespace Kpz.Profile.UniformColour.Certificate

open Schur Schur.HalfLine Schur.ComplexKernel

variable {S : ℕ → Type*} [∀ d, MeasurableSpace (S d)] {D : ∀ m, Cut (S m)}

/-- Only the finite-colour processes enter the hypothesis. In
particular, no limiting kernel or asymptotic-in-colour identity
is required of these processes. -/
theorem Square.of_finite
    (h : ∀ {n : ℕ} {L u x : ℝ}, Large n → 10^27 ≤ L → L^9 ≤ n →
      Square.Geometry u x → Square.side u x ≤ L →
      Square.Circle.AtSquare (canonical.K 0) canonical.Z canonical.J n L u x
        (Clock.rectangle (D n) u x)) :
    Square D measurement where
  kernel {d n x u} hd hn hx hu := by
    have hg := Square.geometry hd hx hu
    have hT := hg.side_bound hd hu.1
    have hL := Square.length_lower hd
    have hn' := (length_ninth hd.positive.le).trans_le (Nat.cast_le.mpr hn)
    rw [readout hg]
    exact Square.Circle.comparison (n:=n) (Q:=fun k => Clock.rectangle (D k) u x)
      canonical_representation hg hL hT (fun k hk =>
        h (hd.mono (Nat.cast_le.mpr (hn.trans hk))) hL (hn'.trans (Nat.cast_le.mpr hk)) hg hT)

end Kpz.Profile.UniformColour.Certificate
