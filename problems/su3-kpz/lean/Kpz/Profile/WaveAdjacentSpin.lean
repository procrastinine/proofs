module

public import Kpz.Profile.WaveAdjacentSpinReference
public import Kpz.Profile.WaveAdjacentSpinTransfer
public import Kpz.Profile.WaveAdjacentStationary

/-!
# Separation by a single measurement of adjacent intervals

We compare three spin heights with the limiting colour integral. The
fixed step is shorter for the first two heights than for the third.
The resulting lower bound needs no shape assumption on the spin height.
The upper bound for an independent mixture of stationary laws uses
the finite calibration of the stationary height.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory

namespace Kpz.Profile.Adjacent.Spin

open Painleve UniformColour.Certificate.Reference

variable {V C : ℝ → ℝ} {d : ℕ}

/-- The estimates required at the three spatial arguments. -/
structure Comparison (d : ℕ) (V C : ℝ → ℝ) : Prop where
  origin : Paired d (3/64) (V 0) (C 0)
  inner : Paired d (3/64) (V (7/4)) (C (7/4))
  outer : Paired d (7/160) (V (7/2)) (C (7/2))

theorem Comparison.lower_of_nodes (h : Comparison d V C) (hd : 10^200 ≤ d)
    (h₀ : ReferenceIntegral 0 0 (C 0/2))
    (h₁ : ReferenceIntegral 0 (7/8) (C (7/4)/2))
    (h₂ : ReferenceIntegral 0 (7/4) (C (7/2)/2)) :
    0.2472063 - (0.00070 + 2*0.00076 + 0.00235)/3.5 * zeta d < ratio V (7/4) ∧
    0.24590 < ratio V (7/4) := by
  have hp : UniformColour.Certificate.Threshold 200 d :=
    UniformColour.Certificate.Threshold.of_nat hd
  obtain ⟨ha,hb,hc,hq,_⟩ := colour_bounds h₀ h₁ h₂
  have hu := (abs_le.mp (h.origin.origin hp ha)).1
  have hv := (abs_le.mp (h.inner.inner hp (by linarith only [hb]))).2
  have hw := (abs_le.mp (h.outer.outer hp hc.le)).1
  rw [ratio,show (2:ℝ)*(7/4) = 7/2 by norm_num] at hq ⊢
  constructor <;> linarith only [hu,hv,hw,hq,(scale_bounds hp).2]

theorem Comparison.lower (h : Comparison d V C) (hd : 10^200 ≤ d) (hC : ColourLaw C) :
    0.24590 < ratio V (7/4) := by
  obtain ⟨h₀,h₁,h₂⟩ := colour_nodes hC
  exact (h.lower_of_nodes hd h₀ h₁ h₂).2

/-- Once the three spin estimates are given relative to the canonical
rectangle limit, the strict lower bound has no numerical hypotheses. -/
theorem Comparison.spin_lower (h : Comparison d V Schur.Rectangle.colour) (hd : 10^200 ≤ d) :
    0.24590 < ratio V (7/4) :=
  h.lower hd Schur.Rectangle.colour_law

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]
  {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {w : Ω → ℝ}

/-- In the mixture the same displacement law is dilated by a width
drawn independently of the displacement. The test is bounded, so no
first moment of the width is needed. -/
theorem Comparison.mixture_gap (h : Comparison d V C) (hd : 10^200 ≤ d) (hC : ColourLaw C)
    (hk : Calibrated stationaryHeight) (hs : μ.map (fun z => -z) = μ)
    (he : ∀ x ∈ Icc (0:ℝ) 2.5, height μ x = stationaryHeight x)
    {y : ℝ} (hy : 0 < y) (hm : Measurable w) (hw : ∀ᵐ ω ∂ν, 0 ≤ w ω) :
    0.000173 < ratio V (7/4) - (∫ ω, ∫ z, window y (w ω*z) ∂μ ∂ν) := by
  linarith only [h.lower hd hC,(stationary_ceiling hk hs he hy).2 ν w hm hw]

/-- The comparison also separates each individual width, including
a width of zero. -/
theorem Comparison.width_gap (h : Comparison d V C) (hd : 10^200 ≤ d) (hC : ColourLaw C)
    (hk : Calibrated stationaryHeight) (hs : μ.map (fun z => -z) = μ)
    (he : ∀ x ∈ Icc (0:ℝ) 2.5, height μ x = stationaryHeight x)
    {y b : ℝ} (hy : 0 < y) (hb : 0 ≤ b) :
    0.000173 < ratio V (7/4) - (∫ z, window y (b*z) ∂μ) := by
  have hu := window_le hs (hk.of_stationary he) hy hb
  unfold ceiling at hu
  linarith only [h.lower hd hC,hu]

end Kpz.Profile.Adjacent.Spin
