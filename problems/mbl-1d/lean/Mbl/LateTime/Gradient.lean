module

public import Mbl.LateTime.Increment
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Averaging the directional derivative on the phase torus

A uniform centered displacement reaches a uniform endpoint from
every starting point. Consequently the difference between the mean
and the value at the starting point is exactly the average derivative
along the displacement, with independent uniform path parameter.
-/

@[expose] public section
noncomputable section

open MeasureTheory UnitAddTorus Finset
open scoped unitInterval

namespace Mbl.LateTime

lemma compact_integrable {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma exp_average {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} (hf : Continuous f) :
    Real.exp (∫ x, f x ∂μ) ≤ ∫ x, Real.exp (f x) ∂μ :=
  convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (ae_of_all _ fun _ => Set.mem_univ _) (compact_integrable hf)
    (compact_integrable hf.rexp)

variable {ι : Type*} [Fintype ι]

/-- The components are derivatives in turns. The hypothesis only asks
for the ordinary one-variable derivative on every straight line. -/
structure PhaseGradient (f : UnitAddTorus ι → ℝ) (g : UnitAddTorus ι → ι → ℝ) : Prop where
  continuous : Continuous f
  continuous_gradient : Continuous g
  along : ∀ x z, HasDerivAt (fun t => f (x + turns t z)) (∑ i, g x i * z i) 0

variable {f : UnitAddTorus ι → ℝ} {g : UnitAddTorus ι → ι → ℝ}

namespace PhaseGradient

theorem derivative (h : PhaseGradient f g) (x : UnitAddTorus ι) (z : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun u => f (x + turns u z)) (∑ i, g (x + turns t z) i * z i) t := by
  have hh := (h.along (x + turns t z) z).comp_of_eq t
    ((hasDerivAt_id' t).sub_const t) (sub_self t).symm
  simpa only [Function.comp_def, mul_one, add_assoc, ← turns_add, add_sub_cancel] using hh

theorem scaled (h : PhaseGradient f g) (s : ℝ) :
    PhaseGradient (fun x => s * f x) (fun x i => s * g x i) := by
  refine ⟨continuous_const.mul h.continuous, ?_, fun x z => ?_⟩
  · exact continuous_pi fun i =>
      continuous_const.mul ((continuous_apply i).comp h.continuous_gradient)
  simpa only [Finset.mul_sum, mul_assoc] using (h.along x z).const_mul s

/-- The derivative at x along the direction chosen by u. -/
def directional (g : UnitAddTorus ι → ι → ℝ) (x : UnitAddTorus ι) (u : ι → I) :=
  ∑ i, g x i * velocity u i

def along_path (g : UnitAddTorus ι → ι → ℝ) (x : UnitAddTorus ι) (p : (ι → I) × I) :=
  directional g (x + turns p.2 (velocity p.1)) p.1

theorem directional_continuous (h : PhaseGradient f g) {X : Type*} [TopologicalSpace X]
    {x : X → UnitAddTorus ι} {u : X → ι → I} (hx : Continuous x) (hu : Continuous u) :
    Continuous (fun y => directional g (x y) (u y)) := by
  refine continuous_finsetSum _ fun i _ => ?_
  exact ((continuous_apply i).comp (h.continuous_gradient.comp hx)).mul
    ((continuous_apply i).comp (velocity_continuous.comp hu))

theorem path_continuous (h : PhaseGradient f g) {X : Type*} [TopologicalSpace X]
    {x : X → UnitAddTorus ι} {p : X → (ι → I) × I} (hx : Continuous x) (hp : Continuous p) :
    Continuous (fun y => along_path g (x y) (p y)) :=
  h.directional_continuous (hx.add (turns_continuous (continuous_subtype_val.comp hp.snd)
    (velocity_continuous.comp hp.fst))) hp.fst

theorem endpoints (h : PhaseGradient f g) (x : UnitAddTorus ι) (u : ι → I) :
    (∫ t : I, along_path g x (u,t)) = f (x + turns 1 (velocity u)) - f x := by
  let F := fun t : ℝ => directional g (x + turns t (velocity u)) u
  have hh : Continuous F :=
    h.directional_continuous
      (continuous_const.add (turns_continuous continuous_id continuous_const)) continuous_const
  have ht : (∫ t in (0:ℝ)..1, F t) =
      f (x + turns 1 (velocity u)) - f (x + turns 0 (velocity u)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h.derivative x (velocity u) t)
      (hh.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    ← integral_subtype measurableSet_Icc, turns_zero, add_zero] at ht
  exact ht

abbrev sampling (ι : Type*) [Fintype ι] : Measure ((ι → I) × I) :=
  (volume : Measure (ι → I)).prod volume

theorem mean_difference (h : PhaseGradient f g) (x : UnitAddTorus ι) :
    (∫ p, along_path g x p ∂sampling ι) = (∫ y, f y ∂haar ι) - f x := by
  have hc : Continuous (along_path g x) :=
    h.path_continuous (continuous_const (y := x)) continuous_id
  rw [sampling, integral_prod _ (compact_integrable hc)]
  simp_rw [h.endpoints x]
  have hc' : Continuous (fun u : ι → I => f (x + turns 1 (velocity u))) :=
    h.continuous.comp (continuous_const.add (turns_continuous continuous_const velocity_continuous))
  rw [integral_sub (compact_integrable hc') (integrable_const _),
    uniform_increment x h.continuous, integral_const, probReal_univ, one_smul]

end PhaseGradient

end Mbl.LateTime
