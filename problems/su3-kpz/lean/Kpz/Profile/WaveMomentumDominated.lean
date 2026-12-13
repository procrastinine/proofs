module

public import Kpz.Profile.WaveMomentumTent

/-!
# Testing almost-everywhere convergence of the momentum response

The squared chord is an integrable majorant for every bounded response.
Consequently only Lebesgue almost-everywhere convergence is needed to
determine each spatial increment.
-/

@[expose] public section

noncomputable section

open Real Filter MeasureTheory
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate.Clock

theorem cosineIncrement_tendsto {M : ℝ → ℝ → ℝ} {R : ℝ → ℝ}
    (hm : ∀ᶠ N in atTop, Measurable (M N)) (hu : ∀ᶠ N in atTop, ∀ k, |M N k| ≤ 1)
    (he : ∀ᵐ k : ℝ, Tendsto (fun N => M N k) atTop (𝓝 (R k))) (x : ℝ) :
    Tendsto (fun N => cosineIncrement (M N) x) atTop (𝓝 (cosineIncrement R x)) := by
  have hae : ∀ᵐ k ∂momentumMeasure, Tendsto (fun N => M N k) atTop (𝓝 (R k)) :=
    he.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
  unfold cosineIncrement
  refine tendsto_integral_filter_of_dominated_convergence (fun k => ‖1-phase (x*k)‖^2)
    ?_ ?_ (chord_mass x).1 ?_
  · filter_upwards [hm] with N hN
    exact ((chord_mass x).1.aestronglyMeasurable.mul hN.aestronglyMeasurable)
  · filter_upwards [hu] with N hN
    refine .of_forall fun k => ?_
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_right (sq_nonneg _) (hN _)
  filter_upwards [hae] with k hk
  exact hk.const_mul _

end Kpz.Profile.UniformColour.Certificate.Clock
