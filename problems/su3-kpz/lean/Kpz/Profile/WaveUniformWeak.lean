module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.Linarith

/-!
# A second-moment argument under weak convergence

If two nonnegative continuous costs have convergent total mean,
neither can lose any mean in the weak limit. For the two cuts of
a rectangle these costs are the squared length of the sum and
the squared length of the difference. Their total only uses the
two marginal second moments.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology BoundedContinuousFunction

namespace Kpz.Profile.UniformColour.Certificate.Angular

variable {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
  {μ : ProbabilityMeasure Ω} {ν : ℕ → ProbabilityMeasure Ω}
  {f g : Ω → ℝ}

private def cap (hf : Continuous f) (hp : ∀ x, 0 ≤ f x) (k : ℕ) : Ω →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => min (f x) (k:ℝ),hf.min continuous_const⟩ k (by
      intro x y
      change dist (min (f x) (k:ℝ)) (min (f y) (k:ℝ)) ≤ _
      rw [Real.dist_eq,abs_le]
      have hx := le_min (hp x) (Nat.cast_nonneg (α := ℝ) k)
      have hy := le_min (hp y) (Nat.cast_nonneg (α := ℝ) k)
      constructor <;> linarith only [hx,hy,min_le_right (f x) (k:ℝ),min_le_right (f y) (k:ℝ)])

private lemma cap_limit (hf : Continuous f) (hp : ∀ x, 0 ≤ f x)
    (hi : Integrable f (μ : Measure Ω)) :
    Tendsto (fun k : ℕ => ∫ x, cap hf hp k x ∂(μ : Measure Ω))
      atTop (𝓝 (∫ x, f x ∂(μ : Measure Ω))) := by
  refine tendsto_integral_of_dominated_convergence f
    (fun k => (cap hf hp k).continuous.aestronglyMeasurable) hi ?_ ?_
  · intro k
    refine .of_forall fun x => ?_
    change ‖min (f x) (k:ℝ)‖ ≤ f x
    rw [Real.norm_of_nonneg (le_min (hp x) (Nat.cast_nonneg k))]
    exact min_le_left _ _
  refine .of_forall fun x => ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (f x))] with k hk
  exact (min_eq_left hk).symm

theorem weak_lower (h : Tendsto ν atTop (𝓝 μ))
    (hf : Continuous f) (hp : ∀ x, 0 ≤ f x) (hi : Integrable f (μ : Measure Ω))
    (hj : ∀ j, Integrable f (ν j : Measure Ω))
    {a : ℝ} (ha : a < ∫ x, f x ∂(μ : Measure Ω)) :
    ∀ᶠ j in atTop, a < ∫ x, f x ∂(ν j : Measure Ω) := by
  obtain ⟨k,hk⟩ := ((cap_limit hf hp hi).eventually (Ioi_mem_nhds ha)).exists
  have hc := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h (cap hf hp k)
  filter_upwards [hc.eventually (Ioi_mem_nhds hk)] with j hj'
  exact lt_of_lt_of_le hj' (integral_mono ((cap hf hp k).integrable (ν j : Measure Ω))
    (hj j) (fun x => min_le_left _ _))

theorem weak_parts (h : Tendsto ν atTop (𝓝 μ))
    (hf : Continuous f) (hg : Continuous g) (hp : ∀ x, 0 ≤ f x) (hq : ∀ x, 0 ≤ g x)
    (hi : Integrable f (μ : Measure Ω)) (hk : Integrable g (μ : Measure Ω))
    (hj : ∀ j, Integrable f (ν j : Measure Ω)) (hl : ∀ j, Integrable g (ν j : Measure Ω))
    (hs : Tendsto (fun j => (∫ x, f x ∂(ν j : Measure Ω)) + (∫ x, g x ∂(ν j : Measure Ω)))
      atTop (𝓝 ((∫ x, f x ∂(μ : Measure Ω)) + (∫ x, g x ∂(μ : Measure Ω))))) :
    Tendsto (fun j => ∫ x, f x ∂(ν j : Measure Ω)) atTop (𝓝 (∫ x, f x ∂(μ : Measure Ω))) := by
  refine tendsto_order.2 ⟨fun _ ha => weak_lower h hf hp hi hj ha,?_⟩
  intro b hb
  let A := ∫ x, f x ∂(μ : Measure Ω)
  let B := ∫ x, g x ∂(μ : Measure Ω)
  change A < b at hb
  have he : B - (b-A)/2 < B := by linarith only [hb]
  have hu : A + B < A + B + (b-A)/2 := by linarith only [hb]
  filter_upwards [weak_lower h hg hq hk hl he,hs.eventually (Iio_mem_nhds hu)] with j hg' hs'
  linarith only [hg',hs']

end Kpz.Profile.UniformColour.Certificate.Angular
