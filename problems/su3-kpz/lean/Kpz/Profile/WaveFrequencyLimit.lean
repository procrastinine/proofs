import Kpz.Profile.WaveFrequencyMass
import Kpz.Profile.ScatterOpticalCurrent

/-!
# Limiting frequency distribution and its tail

The current interval estimate determines the leading tail coefficient
of the symmetric frequency law. A power remainder gives a quantitative
version of the tail asymptotic at every radius greater than one.
-/

noncomputable section

open Real Matrix MeasureTheory Filter Set
open scoped Topology ENNReal

namespace Kpz.Profile

open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G : ℝ → ℝ} {μ ν : ProbabilityMeasure ℝ}

open Frequency Optical

/-- The rescaled frequencies converge from both sides to the same
symmetric law. Its tail coefficient is three halves of the optical
coefficient. -/
theorem StrongLimit.frequency_limit (h : StrongLimit q G) (hd : 2 ≤ d)
    (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    (hm : ∃ L : ℝ, 0 < L ∧ ∀ p y : ℝ, |p-y| ≤ 1 →
      |G p-G y| ≤ L*|p-y| * (1+Real.log |p-y|⁻¹)^11) :
    ∃ μ : ProbabilityMeasure ℝ, FrequencyLaw G μ ∧
      (μ : Measure ℝ).map (fun y => -y) = μ ∧
      Tendsto (rescaledFrequency hH h0 ht) (𝓝[≠] 0) (𝓝 μ) ∧
      0 < coefficient G ∧
      ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ R : ℝ, 1 < R →
        |R^(4/3:ℝ) * tail μ R - 3*coefficient G/2| ≤ C*R^(-η) := by
  obtain ⟨μ,hμ,hν⟩ := h.frequency_law hd hH h0 ht
  obtain ⟨C,η,hC,hη,hi⟩ := h.optical_interval hd hH h0 ht hm
  exact ⟨μ,hμ,hμ.symmetric,hν,coefficient_pos (h.zero_pos hd hH h0 ht),
    (5/2)*C,(2/3)*η,by positivity,by positivity,
    fun _ => tail_of_interval (A := 3*coefficient G) hH h0 ht hν hC.le hη hi⟩

end Kpz.Profile
