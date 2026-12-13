module

public import Kpz.Profile.WaveSchurCurvature
public import Kpz.Profile.WaveSquareGeometry

/-!
# Covariance of the canonical Schur solution at rectangle lengths
-/

@[expose] public section

noncomputable section

open Set Metric Filter
open scoped Topology

namespace Kpz.Profile.Schur.ComplexKernel

open Axis

variable {L : ℝ}


open UniformColour.Certificate

/-- The variance measured in units of the squared fluctuation scale. -/
def measurement (u x : ℝ) :=
  u^2 * spread (Square.side u x) (Real.log (Square.scale u x))

theorem variance (hL : 0 ≤ L) {r : ℝ} (hr : 0 < r) :
    spread L (Real.log r) = -(r^2 * (iteratedDeriv 2
      (fun v => M coeff L (-(r:ℂ),v)) (-(r:ℂ))).re) := by
  have hc := congrArg Complex.re (curvature Picard.flow hL (Real.log r))
  rw [E,Real.exp_log hr,neg_sq,← Complex.ofReal_pow,Complex.ofReal_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.neg_re] at hc
  rw [spread,coeff,hc]
  ring

theorem readout {u x : ℝ} (h : Square.Geometry u x) :
    measurement u x =
      -(u^2 * Square.scale u x ^ 2 * (iteratedDeriv 2
        (fun v => M coeff (Square.side u x) (-(Square.scale u x:ℂ),v))
        (-(Square.scale u x:ℂ))).re) := by
  have hr := zero_lt_one.trans_le h.scale_bounds.1
  rw [measurement,variance (show 0 ≤ Square.side u x from Real.sqrt_nonneg _) hr]
  ring

end Kpz.Profile.Schur.ComplexKernel

