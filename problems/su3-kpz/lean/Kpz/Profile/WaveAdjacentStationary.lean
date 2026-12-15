module

public import Kpz.Profile.WaveAdjacentLaw
public import Kpz.Profile.WavePainleveStationary

/-!
# The adjacent-interval test for the stationary height

The numerical hypothesis is a comparison of the stationary integral
with the reference polynomial at finitely many arguments. It is kept
separate from both the law of the displacements and the law of widths.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory

namespace Kpz.Profile.Adjacent

open Painleve

variable {μ : Measure ℝ}

/-- The samples used in the test are all in the range from 0 to 2.4. -/
theorem Calibrated.of_stationary (hk : Calibrated stationaryHeight)
    (he : ∀ x ∈ Icc (0:ℝ) 2.5, height μ x = stationaryHeight x) :
    Calibrated (height μ) := by
  intro k hm
  obtain ⟨ha,hb⟩ := Grid.range k hm
  rw [he _ ⟨ha,by linarith only [hb]⟩]
  exact hk k hm

/-- Under the finite numerical comparison, every even displacement law
with the stated stationary heights satisfies the ceiling at every
positive length. The same ceiling holds for every independent mixture
of nonnegative widths on an arbitrary probability space. -/
theorem stationary_ceiling [IsProbabilityMeasure μ]
    (hk : Calibrated stationaryHeight) (hs : μ.map (fun z => -z) = μ)
    (he : ∀ x ∈ Icc (0:ℝ) 2.5, height μ x = stationaryHeight x)
    {y : ℝ} (hy : 0 < y) :
    ratio (height μ) y ≤ 0.245727 ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
      (w : Ω → ℝ), Measurable w → (∀ᵐ ω ∂ν, 0 ≤ w ω) →
      (∫ ω, ∫ z, window y (w ω*z) ∂μ ∂ν) ≤ 0.245727 := by
  have hc := Calibrated.of_stationary hk he
  refine ⟨ratio_le hs hc hy,?_⟩
  intro Ω _ ν _ w hm hw
  exact mixture_le hs hc hy hm hw

end Kpz.Profile.Adjacent
