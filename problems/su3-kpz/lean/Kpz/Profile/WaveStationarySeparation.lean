module

public import Kpz.Profile.WaveStationaryGap
public import Kpz.Profile.WavePainleveTiltLimit
public import Kpz.Profile.WaveSchurTilt

/-!
# Quantitative separation from the stationary height at every width
-/

@[expose] public section

noncomputable section

open Set Filter

namespace Kpz.Profile.Schur.Rectangle

open Painleve UniformColour UniformColour.Certificate ComplexKernel

theorem colour_slope (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1.8)
    (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1.8) (hxy : x ≤ y) :
    colour y ≤ colour x + (y-x) := by
  obtain ⟨T⟩ := tilt_exists
  have h := T.slope_limit (by linarith only [hx.1] : 0 ≤ x/2)
    (by linarith only [hy.2] : y/2 ≤ 1) (by linarith only [hxy])
    (colour_integral hx) (colour_integral hy)
  linarith only [h]

theorem colour_secant (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1.8)
    (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1.8) (hxy : x ≤ y) :
    y*(colour x-colour 0) ≤ x*(colour y-colour 0) := by
  obtain ⟨T⟩ := tilt_exists
  have h₀ : ReferenceIntegral 0 0 (colour 0/2) := by
    simpa using colour_integral (x:=0) (by norm_num)
  have h := T.secant_limit (by linarith only [hx.1] : 0 ≤ x/2)
    (by linarith only [hy.2] : y/2 ≤ 1) (by linarith only [hxy])
    (colour_integral hx) (colour_integral hy) h₀
  linarith only [h]

variable {S : ℕ → Type*} [∀ d, MeasurableSpace (S d)] {D : ∀ d, Cut (S d)} {d : ℕ}

/-- The two displacements depend only on the trial dilation. No density,
moment or Fourier hypothesis on the stationary reference is needed. -/
theorem height_gap (he : Effective D measurement) (hd : Large d) (b : ℝ) (hb : 0 < b) :
    0.0001467 < |(D d).limitNorm 0 ^2-b*stationaryHeight 0| +
      |(D d).limitNorm (b*testPoint)^2-b*stationaryHeight testPoint| :=
  stationary_gap he hd colour_slope colour_secant b hb

end Kpz.Profile.Schur.Rectangle
