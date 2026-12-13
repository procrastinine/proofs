module

public import Mbl.Localization.WeakHopping

/-!
# Near-optimal Anderson decay on every interval

For each positive exponent loss ε and sufficiently small hopping g the
eigenfunction correlator through a fixed pair at distance d is at most
g^((1−ε)d) on every interval at once. The bad probability is at most
g^(εsβd/32), where β is the conditional concentration exponent and
0 < s < β. The proof uses no conditions on the exterior fields.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Finset Matrix MeasureTheory
open scoped ENNReal

open Mbl.Probability

namespace Extension

variable {A : Matrix ℤ ℤ ℝ} {i k : ℤ} {M ρ β s ε g : ℝ}
    {μ : Measure (ℤ → ℝ)} [IsProbabilityMeasure μ]

theorem span_pos (hik : i < k) : 1 ≤ span i k := by unfold span; omega

/-- The near-optimal exponent holds on the local good event. -/
theorem Good.sharp {x : ℤ → ℝ} (ha : Background A g)
    (h : Good ha.hermitian i k M (g ^ (ε / 16)) x)
    (hik : i < k) (hm : BoundedNear A x i k M)
    (hg : 0 < g) (hε : 0 < ε) (hw : Weak M ρ β s ε g) :
    AllIntervals A x i k ((g ^ (1 - ε)) ^ span i k) :=
  (h.all_intervals ha hik hm hg hw.one (by positivity)
    (Real.rpow_le_one hg.le hw.one (by positivity))).mono (hw.spatial hg (span_pos hik))

/-- A field event confined to the finite neighborhood controls every
allowed exterior at the same time. -/
theorem certificate_failure (ha : A.IsHermitian) (hik : i < k)
    (hμ : ∀ j ∈ neighborhood i k, ConditionalBound μ j (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 < s) (hsβ : s < β) (hβ : β ≤ 1)
    (hM : 0 ≤ M) (hg : 0 < g) (hε : 0 < ε) (hw : Weak M ρ β s ε g) :
    μ {x | ¬ Good ha i k M (g ^ (ε / 16)) x} ≤
      ENNReal.ofReal ((g ^ (ε * s * β / 32)) ^ span i k) := by
  have hr := (hw.rate_small hg hε hs (hs.trans hsβ)).trans_lt (by norm_num : (1 : ℝ) / 4 < 1)
  exact (bad_core_measure ha hik hμ hρ hs.le hsβ hβ hM (by positivity) hr).trans
    (ENNReal.ofReal_le_ofReal (hw.probability hg hM hρ hε hs hsβ (span_pos hik)))

/-- With a specified pair of sites, all finite intervals share the same
spatial exponent, for every orthonormal eigenbasis simultaneously. -/
theorem sharp_intervals (ha : Background A g) (hik : i < k)
    (hμ : ∀ j ∈ neighborhood i k, ConditionalBound μ j (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 < s) (hsβ : s < β) (hβ : β ≤ 1)
    (hM : 0 ≤ M) (hg : 0 < g) (hε : 0 < ε) (hw : Weak M ρ β s ε g) :
    μ {x | BoundedNear A x i k M ∧ ¬ AllIntervals A x i k ((g ^ (1 - ε)) ^ span i k)} ≤
      ENNReal.ofReal ((g ^ (ε * s * β / 32)) ^ span i k) := by
  refine (measure_mono ?_).trans
    (certificate_failure ha.hermitian hik hμ hρ hs hsβ hβ hM hg hε hw)
  rintro x ⟨hm, hn⟩ he
  exact hn (Good.sharp ha he hik hm hg hε hw)

/-- Weak-hopping parameterization by a fixed positive exponent loss.
The small-hopping threshold depends only on the field bounds and ε.
The field hypotheses are imposed just in the neighborhood of the pair. -/
theorem all_intervals_exponent (hρ : 0 ≤ ρ) (hs : 0 < s) (hsβ : s < β)
    (hβ : β ≤ 1) (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ g₀ > 0, ∀ g : ℝ, 0 < g → g < g₀ →
      ∀ (A : Matrix ℤ ℤ ℝ), Background A g →
      ∀ i k : ℤ, i < k → ∀ (μ : Measure (ℤ → ℝ)) [IsProbabilityMeasure μ],
      (∀ j ∈ neighborhood i k, ConditionalBound μ j (powerLaw ρ β)) →
      (∀ᵐ x ∂μ, BoundedNear A x i k M) →
      μ {x | ¬ AllIntervals A x i k ((g ^ (1 - ε)) ^ span i k)} ≤
        ENNReal.ofReal ((g ^ (ε * s * β / 32)) ^ span i k) := by
  obtain ⟨g₀, hp, ht⟩ := weak_threshold M ρ hε hs (hs.trans hsβ)
  refine ⟨g₀, hp, ?_⟩
  intro g hg hg' A ha i k hik ν _ hν hm
  refine (measure_mono_ae ?_).trans
    (sharp_intervals ha hik hν hρ hs hsβ hβ hM hg hε (ht g hg hg'))
  exact hm.mono fun _ hx hbad => ⟨hx, hbad⟩

end Extension

end Mbl.Localization
