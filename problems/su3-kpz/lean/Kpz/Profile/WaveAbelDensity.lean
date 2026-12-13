module

public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Differentiation of a normalized density

The Brillouin measure is the restriction of Lebesgue measure to an
interval, divided by its length. A bound on short-interval masses
therefore gives a pointwise bound at almost every centre, including
simultaneously all predicates on the centre.
-/
@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal

namespace Kpz.Profile.Cut.Abel

theorem density_bound {s : Set ℝ} (hs : MeasurableSet s)
    {a : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (ha : Integrable a (ENNReal.ofReal L⁻¹ • volume.restrict s)) :
    ∀ᵐ k ∂(ENNReal.ofReal L⁻¹ • volume.restrict s), ∀ B : ℝ,
      (∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        (∫ x in closedBall k δ, a x ∂(ENNReal.ofReal L⁻¹ • volume.restrict s)) ≤ δ*B) →
      a k ≤ L*B/2 := by
  have hc : ENNReal.ofReal L⁻¹ ≠ 0 := by positivity
  have hi : IntegrableOn a s :=
    (integrable_smul_measure hc ENNReal.ofReal_ne_top).mp ha
  have h := IsUnifLocDoublingMeasure.ae_tendsto_average volume
    (hi.integrable_indicator hs).locallyIntegrable 1
  apply Measure.ae_smul_measure
  rw [ae_restrict_iff' hs]
  filter_upwards [h] with k hk hks B hB
  have hm : ∀ᶠ δ : ℝ in 𝓝[>] 0, k ∈ closedBall k (1*δ) := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact mem_closedBall_self (by simpa using (show 0 < δ from hδ).le)
  have ht := hk (fun _ : ℝ => k) id tendsto_id hm
  rw [indicator_of_mem hks] at ht
  refine le_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with δ hδ hδ'
  change 0 < δ at hδ
  have he := hB δ hδ (show δ < 1 from hδ').le
  rw [Measure.restrict_smul,integral_smul_measure,ENNReal.toReal_ofReal (inv_nonneg.mpr hL.le),
    smul_eq_mul,Measure.restrict_restrict measurableSet_closedBall] at he
  change (⨍ x in closedBall k δ, s.indicator a x) ≤ _
  rw [setAverage_eq,Measure.real,Real.volume_closedBall,ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul,integral_indicator hs,Measure.restrict_restrict hs,inter_comm]
  rw [inv_mul_le_iff₀ hL] at he
  rw [inv_mul_le_iff₀ (by positivity)]
  exact he.trans_eq (by ring)

end Kpz.Profile.Cut.Abel
