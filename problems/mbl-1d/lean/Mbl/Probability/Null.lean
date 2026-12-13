module

public import Mbl.Probability.PowerLaw

/-!
# Zero-threshold events from positive power laws

A bound at every positive threshold already excludes the event at
threshold zero. This applies to outer probability as well, with no
measurability requirement on the original event.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace Mbl.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {S : Set Ω} {C s : ℝ}

theorem null_of_powerLaw (hs : 0 < s)
    (h : ∀ w : ℝ, 0 < w → μ S ≤ powerLaw C s w) : μ S = 0 := by
  have ht : Tendsto (powerLaw C s) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (powerLaw C s) :=
      ENNReal.continuous_ofReal.comp (continuous_const.mul (Real.continuous_rpow_const hs.le))
    simpa [powerLaw, Real.zero_rpow hs.ne'] using hc.continuousWithinAt
      (s := Set.Ioi 0) (x := 0) |>.tendsto
  exact le_zero_iff.mp (ge_of_tendsto ht ((eventually_mem_nhdsWithin).mono h))

end Mbl.Probability
