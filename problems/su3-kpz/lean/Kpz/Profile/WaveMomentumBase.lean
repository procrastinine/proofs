module

public import Kpz.Profile.WaveUniformCut
public import Kpz.Profile.WaveMomentumTime
public import Kpz.Transport.MomentsWeight
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Joint momentum and frequency on a cut

The cut measure gives momentum k the infinite density 1/(2πk²).
At that momentum the frequency is a sample from one probability
law rescaled by the three-halves power of |k|.
-/

@[expose] public section

noncomputable section

open Real MeasureTheory
open scoped ENNReal

namespace Kpz.Profile.UniformColour.Certificate.Clock

open Kpz.Transport

variable {Ω : Type*} [MeasurableSpace Ω]

def momentumMeasure : Measure ℝ :=
  volume.withDensity (fun k : ℝ => ENNReal.ofReal (weight 1 k / (2*π)))

instance : SFinite momentumMeasure := by unfold momentumMeasure; infer_instance

def pairAt (z : ℝ × ℝ) : ℝ × ℝ := (-z.1,z.2 * time z.1)

lemma pairAt_measurable : Measurable pairAt :=
  measurable_fst.neg.prodMk (measurable_snd.mul (time_continuous.measurable.comp measurable_fst))

/-- The minus sign in the first coordinate records the convention
that the initial momentum is the generator of reversed translation. -/
structure JointImage (D : Cut Ω) (μ : ProbabilityMeasure ℝ) : Prop where
  momentum : ∀ t, Measurable (D.p t)
  velocity : Measurable D.ω
  law : D.ν.map (fun y => (D.p 0 y,D.ω y)) =
    (momentumMeasure.prod (μ : Measure ℝ)).map pairAt

end Kpz.Profile.UniformColour.Certificate.Clock
