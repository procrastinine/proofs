import Kpz.Profile.LimitExcluded

/-!
# Large rapidities, close rapidities and unmatched marks

Coupling the two lists on a common stream of marks allows unmatched
labels to be counted one at a time. The rapidity bounds are expressed
in terms of the intensity measure, so they require no lower bound on
the total intensity.
-/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal
namespace Kpz.Profile

variable {X : Type*} [MeasurableSpace X]
variable {r : ℝ≥0} {ν : Measure X} [IsProbabilityMeasure ν] {v : X → ℝ}
variable {W : Set X} {N R D : ℝ}

/-- Intensity estimates for the count, unmatched marks, outer rapidities,
and the mass of an arbitrary interval of radius 1/R. -/
structure MarkBounds (r : ℝ≥0) (ν : Measure X) (v : X → ℝ) (W : Set X) (N R D : ℝ) : Prop where
  rapidity : Measurable v
  unmatched : MeasurableSet W
  count_le : (r:ℝ) ≤ D
  unmatched_le : (r:ℝ)*ν.real W ≤ D/N
  large_le : (r:ℝ)*ν.real {x | R < |v x|} ≤ D/R
  interval_le : ∀ a : ℝ, (r:ℝ)*ν.real {x | |a-v x| < 1/R} ≤ D/R

def excludedMarks (v : X → ℝ) (W : Set X) (R : ℝ) : Set (Sample X) :=
  excluded (W ∪ {x | R < |v x|}) {p | |v p.1-v p.2| < 1/R}

omit [IsProbabilityMeasure ν] in
theorem MarkBounds.measurable (h : MarkBounds r ν v W N R D) :
    MeasurableSet (excludedMarks v W R) :=
  measurable_excluded (h.unmatched.union (measurableSet_lt measurable_const h.rapidity.abs))
    (measurableSet_lt ((h.rapidity.comp measurable_fst).sub
      (h.rapidity.comp measurable_snd)).abs measurable_const)

private lemma MarkBounds.pair (h : MarkBounds r ν v W N R D) :
    (r:ℝ)*(ν.prod ν).real {p | |v p.1-v p.2| < 1/R} ≤ D/R := by
  let V := {p : X × X | |v p.1-v p.2| < 1/R}
  have hm : MeasurableSet V :=
    measurableSet_lt ((h.rapidity.comp measurable_fst).sub
      (h.rapidity.comp measurable_snd)).abs measurable_const
  have hi := (integrable_const (μ := ν.prod ν) (1:ℝ)).indicator hm
  have he := integral_indicator_const (μ := ν.prod ν) (1:ℝ) hm
  rw [smul_eq_mul, mul_one] at he
  change _ * (ν.prod ν).real V ≤ _
  rw [← he, integral_prod _ hi, ← integral_const_mul]
  refine (integral_mono (hi.integral_prod_left.const_mul (r:ℝ))
    (integrable_const (D/R)) (fun x => ?_)).trans_eq (by simp)
  have hx : (fun y => V.indicator (fun _ => (1:ℝ)) (x,y)) =
      {y | |v x-v y| < 1/R}.indicator (fun _ => (1:ℝ)) := rfl
  simp only [hx]
  have hx' : MeasurableSet {y | |v x-v y| < 1/R} :=
    measurableSet_lt ((measurable_const (a := v x)).sub h.rapidity).abs measurable_const
  rw [integral_indicator_const _ hx',smul_eq_mul,mul_one]
  exact h.interval_le _

/-- The excluded probability is bounded by a single power of R⁻¹. -/
theorem MarkBounds.excluded_le (h : MarkBounds r ν v W N R D)
    (hR : 0 < R) (hRN : R ≤ N) (hD : 1 ≤ D) :
    (sampleLaw r ν).real (excludedMarks v W R) ≤ 3*D^2/R := by
  have hD' := zero_lt_one.trans_le hD
  refine (sample_excluded r ν
    (h.unmatched.union (measurableSet_lt measurable_const h.rapidity.abs))
    (measurableSet_lt ((h.rapidity.comp measurable_fst).sub
      (h.rapidity.comp measurable_snd)).abs measurable_const)).trans ?_
  have hu : (r:ℝ)*ν.real (W ∪ {x | R < |v x|}) ≤ D/R + D/R := by
    refine (mul_le_mul_of_nonneg_left (measureReal_union_le _ _) r.coe_nonneg).trans ?_
    rw [mul_add]
    exact add_le_add (h.unmatched_le.trans (div_le_div_of_nonneg_left hD'.le hR hRN)) h.large_le
  have hv : (r:ℝ)^2*(ν.prod ν).real {p | |v p.1-v p.2| < 1/R} ≤ D*(D/R) := by
    rw [sq, mul_assoc]
    exact mul_le_mul h.count_le h.pair (by positivity) hD'.le
  refine (add_le_add hu hv).trans ?_
  field_simp
  nlinarith

end Kpz.Profile
