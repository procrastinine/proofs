import Kpz.ModeExclusion.DensityLift
import Kpz.ModeExclusion.HeightStationary

/-!
# Conditional Brownian absolute continuity on compact intervals

The conditional law of the later path is needed only after subtracting
a constant and restricting to the observed interval. To apply the
variation estimate, we extend this law to two complete paths preserving
both of their Brownian marginals.
-/
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal RealInnerProductSpace

namespace Kpz.ModeExclusion

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : Ω → ℝ → ℝ} {x y δ η : ℝ}

namespace Height

variable {H : ℝ → Ω → ℝ → ℝ} {a τ w t : ℝ}


def initialPath (H : ℝ → Ω → ℝ → ℝ) (ω : Ω) (x : ℝ) :=
  H 0 ω x - H 0 ω 0

def localPath (H : ℝ → Ω → ℝ → ℝ) (R : ℝ) (ω : Ω) (x : ℝ) :=
  if x ∈ Set.Icc (-R) R then H 1 ω x - H 1 ω (-R) else 0

/-- With Brownian stationary increments, the unconditional law of
the later local path is exactly the Brownian reference measure. -/
def LocalAC (μ : Measure Ω) (H : ℝ → Ω → ℝ → ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → DensityLift.Conditional μ (localPath H R) (initialPath H)

private def observeSquare (x y δ : ℝ) (p : (ℝ → ℝ) × (ℝ → ℝ)) :=
  square 1 ((Real.sqrt (2*δ))⁻¹ * (p.1 (x+δ) - p.1 x)) *
    square 1 ((Real.sqrt (2*δ))⁻¹ * (p.2 (y+δ) - p.2 y))

private lemma square_measurable (x y δ : ℝ) : Measurable (observeSquare x y δ) := by
  unfold observeSquare square
  fun_prop

omit [MeasurableSpace Ω] in
private lemma square_inside {R : ℝ} (hx : x ∈ Set.Icc (-R) R)
    (hx' : x+δ ∈ Set.Icc (-R) R) (y : ℝ) (ω ξ : Ω) :
    observeSquare x y δ (localPath H R ω,initialPath H ξ) =
      square 1 (increment (H 1) x δ ω) * square 1 (increment (H 0) y δ ξ) := by
  simp only [observeSquare,localPath,ite_eq_left hx,ite_eq_left hx',initialPath,
    sub_sub_sub_cancel_right,increment]

theorem Scaling.compact (h : Scaling μ H) (hac : LocalAC μ H) : CompactLaw (unitKernel μ H) := by
  intro R hR
  have hκ := hac R hR
  obtain ⟨J,hJ,ha,hf,hg,hm⟩ := hκ.lift
  refine ⟨Ω,Ω,_,_,μ,μ,J,inferInstance,inferInstance,hJ,H 1,H 0,hf,hg,ha,
    (h.brownian 1 zero_le_one).grid,(h.brownian 0 le_rfl).grid,?_⟩
  intro x y δ hδ hx hx' _ _
  have he := congrArg (fun M => ∫ p, observeSquare x y δ p ∂M) hm.map_eq
  have hs := square_measurable x y δ
  rw [integral_map hm.measurable.aemeasurable hs.aestronglyMeasurable,
    integral_map (hκ.1.prodMk hκ.2.1).aemeasurable hs.aestronglyMeasurable] at he
  rw [← h.realize x y δ hδ (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)]
  change (∫ p : Ω × Ω, observeSquare x y δ (localPath H R p.1,initialPath H p.2) ∂J)
    = _ at he
  simp only [square_inside hx hx' y] at he
  exact he

end Height
end Kpz.ModeExclusion
