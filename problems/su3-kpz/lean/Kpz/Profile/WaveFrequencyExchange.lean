import Kpz.Profile.SharpPhysical
import Kpz.Profile.WaveFrequencyBand
import Kpz.Profile.WaveFrequencyEndpoint
import Kpz.Profile.WaveFrequencyHigh
import Kpz.Profile.WaveFrequencyStrict
import Kpz.Profile.ScatterOpticalUniform

/-!
# Frequency moments of the exchange chain

For each normalized charge the same symmetric law determines the
moving frequency tails, the subcritical moments, and all signed
spatial coefficients below order two. At and above the critical
order one must retain microscopic information. The finite constant
at the critical order includes a short-time integral, and the higher
coefficients are moments of the current at zero momentum.
-/

noncomputable section

open Real Matrix MeasureTheory Filter Set
open scoped Topology ENNReal

namespace Kpz.Profile

open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G : ℝ → ℝ} {μ ν : ProbabilityMeasure ℝ}

open Frequency Optical

/-- The frequency asymptotics and line-shape constraints for the
fundamental exchange Hamiltonian at product trace. -/
theorem exchange_frequency_moments (hd : 2 ≤ d)
    (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) :
    ∃ (G : ℝ → ℝ) (μ : ProbabilityMeasure ℝ), StrongLimit q G ∧ FrequencyLaw G μ ∧
      (μ : Measure ℝ).map (fun y => -y) = μ ∧
      Tendsto (rescaledFrequency hH h0 ht) (𝓝[≠] 0) (𝓝 μ) ∧
      0 < coefficient G ∧
      (∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ R : ℝ, 1 < R →
        |R^(4/3:ℝ)*tail μ R - 3*coefficient G/2| ≤ C*R^(-η)) ∧
      (∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ k v : ℝ, 0 < v →
        |v^(4/3:ℝ)*tail (Sk q k) v - Dk k^2*(3*coefficient G)/2| ≤
          C*Dk k^2 * (v^η + (|k| / v^(2/3:ℝ))^η)) ∧
      (∀ a : ℝ, 1 < a → let D := 3*coefficient G/2*(1-a^(-4/3:ℝ))
        0 < D ∧ ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ k v : ℝ, 0 < v →
          |v^(4/3:ℝ)*(Sk q k).real {w | v < |w| ∧ |w| ≤ a*v} - Dk k^2*D| ≤
            C*Dk k^2 * (v^η + (|k| / v^(2/3:ℝ))^η)) ∧
      (∀ p : ℝ, 0 < p → p < 4/3 →
        Integrable (fun w => |w|^p) (μ : Measure ℝ) ∧ 0 < freqMoment μ p ∧
        ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ k : ℝ, k ≠ 0 →
          |freqMoment (Sk q k) p / |k|^(3*p/2) - freqMoment μ p| ≤ C*|k|^η) ∧
      (IntegrableOn (timePart (Ik q) G 0) (Ioi 0) ∧ IntegrableOn (profilePart G) (Ioi 0) ∧
        ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ k : ℝ, 0 < |k| → |k| ≤ 1 →
          |freqMoment (Sk q k) (4/3) / Dk k^2 - 3*coefficient G*log (1/|k|) -
            endpointConstant (Ik q) G| ≤ C*|k|^η) ∧
      (∀ p : ℝ, 4/3 < p →
        Integrable (fun w => |w|^(p-2)) (Ik q 0) ∧
        0 < (∫ w, |w|^(p-2) ∂Ik q 0) ∧
        ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ k : ℝ, 0 < Dk k →
          |freqMoment (Sk q k) p / Dk k^2 - ∫ w, |w|^(p-2) ∂Ik q 0| ≤ C*|k|^η) ∧
      (∀ ℓ : ℝ, 0 < ℓ → ℓ < 2 →
        momentCoefficient G ℓ = (2*momentNormalizer (2*ℓ/3)/(3*momentNormalizer ℓ)) *
          freqMoment μ (2*ℓ/3)) ∧
      UniformAmplitudes d G μ := by
  let : NeZero (d-1) := ⟨by omega⟩
  obtain ⟨_,G,_,h,_,_,_,hm,_⟩ := exchange_profile hd hH h0 ht
  obtain ⟨μ,hμ,hs,hl,hD,hr⟩ := h.frequency_limit hd hH h0 ht hm
  exact ⟨G,μ,h,hμ,hs,hl,hD,hr,h.frequency_tail hd hH h0 ht hm,
    fun _ => h.frequency_band hd hH h0 ht hm,fun _ hp hp' =>
      ⟨(h.frequency_moment hd hH h0 ht hμ hp hp').1,h.frequency_moment_pos hd hH h0 ht hμ hp hp',
        h.frequency_moment_rate hd hH h0 ht hμ hp hp'⟩,
    h.frequency_endpoint hd hH h0 ht hm,fun _ => h.frequency_high hd hH h0 ht,
    fun _ => h.momentCoefficient_frequency hd hH h0 ht hμ,
    h.rectangular_amplitudes hd hH h0 ht hμ⟩

end Kpz.Profile
