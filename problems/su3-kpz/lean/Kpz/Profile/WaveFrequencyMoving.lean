import Kpz.Profile.WaveFrequencyLimit
import Kpz.Profile.WaveFrequencyBounds

/-!
# The frequency tail at nonzero momentum

When the cutoff exceeds the critical frequency scale, a current
interval asymptotic gives a tail estimate directly in the original
charge measure. The error is uniform in both momentum and cutoff,
including at frequencies tending to zero with momentum.
-/

noncomputable section

open Real Matrix MeasureTheory Filter Set
open scoped Topology ENNReal

namespace Kpz.Profile

open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G : ℝ → ℝ} {μ ν : ProbabilityMeasure ℝ}

open Optical

/-- The unscaled tail has the same coefficient as the limiting
frequency law whenever v tends to zero and |k|/v^(2/3) tends to zero. -/
theorem StrongLimit.frequency_tail (h : StrongLimit q G) (hd : 2 ≤ d)
    (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    (hm : ∃ L : ℝ, 0 < L ∧ ∀ p y : ℝ, |p-y| ≤ 1 →
      |G p-G y| ≤ L*|p-y| * (1+Real.log |p-y|⁻¹)^11) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ k v : ℝ, 0 < v →
      |v^(4/3:ℝ)*Frequency.tail (Sk q k) v - Dk k^2*(3*coefficient G)/2| ≤
        C*Dk k^2 * (v^η + (|k| / v^(2/3:ℝ))^η) := by
  obtain ⟨M,δ,hM,hδ,hδ',he⟩ := h.optical_mass hd hH h0 ht hm
  refine ⟨3*M,δ,by positivity,hδ,fun k v hv => ?_⟩
  have := (swapBond d).Sk_prob hH h0 ht k
  exact tail_of_ward (sq_nonneg _)
    (fun r => Kpz.setIntegral_sq_of_ward (Sk_ward hH h0 ht k) _ measurableSet_Icc)
    hM.le hδ hδ' (abs_nonneg k) (he k) hv

end Kpz.Profile
