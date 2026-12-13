import Kpz.Profile.ScatterMomentOptimizer
import Kpz.Profile.SharpPhysical

/-!
# Two-row lower bounds for physical amplitudes

All nontrivial rectangular heights and all choices of rapidity and
scale are available at once. The optimal height gives strictly positive
bounds independent of the site dimension.
-/

noncomputable section

open Matrix Real MeasureTheory
namespace Kpz.Profile
open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum Optical

variable {d a : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ} {G : ℝ → ℝ}

theorem StrongLimit.peak_amplitudes (h : StrongLimit q G)
    (hd : 2 ≤ d) (hh : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0) :
    let c := varianceRatio d (d/2)
    3/5 ≤ peakGain c ∧
      peakGain c ≤ normalizer * G 0 ∧ peakGain c ≤ smoothNormalizer * coefficient G :=
  ⟨peakGain_uniform (varianceRatio_half hd),
    h.mixed_amplitudes hd hh h₀ ht (by omega : 1 ≤ d/2) (by omega) _ _⟩

theorem StrongLimit.mixed_uniform (h : StrongLimit q G)
    (hd : 2 ≤ d) (hh : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0) :
    18/65 ≤ G 0 ∧ 1/12 ≤ coefficient G := by
  obtain ⟨h₁,h₂,h₃⟩ := h.peak_amplitudes hd hh h₀ ht
  constructor
  · apply le_of_mul_le_mul_left _ normalizer_pos
    linarith only [h₁,h₂,normalizer_le]
  · apply le_of_mul_le_mul_left _ smoothNormalizer_pos
    linarith only [h₁,h₃,smoothNormalizer_le]

theorem exchange_mixed_amplitudes (hd : 2 ≤ d) (hh : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0) :
    ∃ G, StrongLimit q G ∧ 18/65 ≤ G 0 ∧ 1/12 ≤ coefficient G ∧
      (∀ a : ℕ, 1 ≤ a → a < d → ∀ r A : ℝ,
        mixedGain (varianceRatio d a) r A ≤ normalizer * G 0 ∧
        mixedGain (varianceRatio d a) r A ≤ smoothNormalizer * coefficient G) ∧
      3/5 ≤ peakGain (varianceRatio d (d/2)) ∧
      peakGain (varianceRatio d (d/2)) ≤ normalizer * G 0 ∧
      peakGain (varianceRatio d (d/2)) ≤ smoothNormalizer * coefficient G := by
  obtain ⟨G,h,_⟩ := exchange_limit hd hh h₀ ht
  obtain ⟨hG,hD⟩ := h.mixed_uniform hd hh h₀ ht
  exact ⟨G,h,hG,hD,fun _ => h.mixed_amplitudes hd hh h₀ ht,h.peak_amplitudes hd hh h₀ ht⟩

end Kpz.Profile
