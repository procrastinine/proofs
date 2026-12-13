import Kpz.Profile.ScatterMomentPhysical
import Kpz.Profile.ScatterMomentAllScales
import Kpz.Profile.ScatterMomentLower
import Kpz.Profile.ScatterMomentMellin

/-!
# Dimension-free bounds up to the critical order

The square-root transform controls all absolute moments of order
between one and four thirds. The bound has a simple pole at the
upper endpoint. It also gives an improved numerical lower bound on
the optical coefficient, with no asymptotic estimates on the
dimension of the spin representation.
-/

noncomputable section

open Matrix Real MeasureTheory
namespace Kpz.Profile
open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum Optical

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G : ℝ → ℝ} {μ : ProbabilityMeasure ℝ} {p : ℝ}

theorem StrongLimit.frequency_power_lower (H : StrongLimit q G)
    (hd : 2 ≤ d) (hq : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0) (hμ : FrequencyLaw G μ)
    (hp : 1 < p) (hp' : p < 4/3) :
    squareLower p ≤ freqMoment μ p*rootNormalizer p ∧
      freqMoment μ p*rootNormalizer p ≤ freqMoment μ p*rootUpper p := by
  have hi : Integrable abs (μ : Measure ℝ) := by
    simpa only [Real.rpow_one] using (H.frequency_moment hd hq h₀ ht hμ zero_lt_one (by norm_num)).1
  have hi' := (H.frequency_moment hd hq h₀ ht hμ (zero_lt_one.trans hp) hp').1
  have he := H.frequency_mixed_uniform hd hq h₀ ht hμ
  refine ⟨moment_test hp hp' hi hi' he.le ?_,mul_le_mul_of_nonneg_left
    (root_upper hp (by linarith)).2 (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg x) _)⟩
  intro t ht'
  have h := H.frequency_square_root hd hq h₀ ht hμ t
  rw [abs_of_pos ht',add_comm] at h
  exact le_sub_iff_add_le.mpr h

theorem StrongLimit.mixed_optical_lower (H : StrongLimit q G)
    (hd : 2 ≤ d) (hq : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0) :
    7/75 ≤ coefficient G := by
  obtain ⟨h₁,_,h₃⟩ := H.peak_amplitudes hd hq h₀ ht
  apply le_of_mul_le_mul_left _ smoothNormalizer_pos
  linarith only [h₁,h₃,smoothNormalizer_small]

end Kpz.Profile
