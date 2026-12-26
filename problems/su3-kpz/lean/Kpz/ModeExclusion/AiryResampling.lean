import Kpz.ModeExclusion.AiryTransition

/-!
# The original and resampled height observations

A single joint distribution gives both Brownian marginals and the
mixed moments in the unit-time kernel. On the resampled interval
the initial increments come entirely from the second sample.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal RealInnerProductSpace

namespace Kpz.ModeExclusion

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : Ω → ℝ → ℝ} {H : ℝ → Ω → ℝ → ℝ} {r : ℝ}

open Growth SpatialBrownian

namespace Height

variable {K : Ω → ℝ → ℝ → ℝ}

namespace AiryTransition

variable (hk : AiryTransition μ H K) (h : Scaling μ H) (hac : LocalAC μ H)
include hk h hac

lemma paths (hr : 0 ≤ r) :
    IdentDistrib (fun p => (resampled H r p,K p.1))
      (fun ω => (initialPath H ω,K ω)) (μ.prod μ) μ :=
  h.initial.splice_law (hac 1 one_pos).2.1 initial_zero hk.measurable hk.independent hr

lemma input (hr : 0 ≤ r) : SpatialBrownian (μ.prod μ) (resampled H r) :=
  h.initial.transfer (((hk.paths h hac hr).comp measurable_fst).symm)
    (h.resampled_paths r)

lemma joint (hr : 0 ≤ r) :
    IdentDistrib (fun p => (evolved H K r p,resampled H r p))
      (fun ω => ((fun z => H 1 ω z - H 0 ω 0),initialPath H ω)) (μ.prod μ) μ := by
  have hj := (hk.paths h hac hr).comp (measurable_evolve.prodMk measurable_fst)
  refine hj.trans (IdentDistrib.of_ae_eq hj.aemeasurable_snd ?_)
  filter_upwards [hk.output h] with ω hw
  exact Prod.ext hw rfl

lemma grid (hr : 0 ≤ r) : BrownianGrid (μ.prod μ) (evolved H K r) :=
  ((h.brownian 1 one_pos.le).pin (fun ω => H 0 ω 0)).grid.transfer
    (((hk.joint h hac hr).comp measurable_fst).symm)

private def observed (x y δ : ℝ) (p : (ℝ → ℝ) × (ℝ → ℝ)) :=
  square 1 ((Real.sqrt (2*δ))⁻¹ * (p.1 (x+δ) - p.1 x)) *
    square 1 ((Real.sqrt (2*δ))⁻¹ * (p.2 (y+δ) - p.2 y))

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] hk h hac in
private lemma measurable_observed (x y δ : ℝ) : Measurable (observed x y δ) := by
  unfold observed square
  fun_prop

lemma observes (hr : 0 ≤ r) (z : ℝ) :
    Realizes (unitKernel μ H) (μ.prod μ) (evolved H K r) (initialPath H ∘ Prod.snd)
      (Set.Icc z (z+r)) (Set.Icc 0 r) := by
  intro x y δ hδ _ _ hy hy'
  have he := ((hk.joint h hac hr).comp (measurable_observed x y δ)).integral_eq
  refine Eq.trans ?_ (h.realize x y δ hδ trivial trivial trivial trivial)
  have hi (p : Ω × Ω) (t : ℝ) (ht : t ∈ Set.Icc 0 r) :
      resampled H r p t = initialPath H p.2 t := by
    rw [resampled,splice_inside _ _ ht,initial_zero, sub_zero]
  simpa only [Function.comp_apply,observed,hi _ _ hy,hi _ _ hy',initialPath,increment,
    sub_sub_sub_cancel_right] using he

end AiryTransition

end Height

end Kpz.ModeExclusion
