module

public import Kpz.Profile.WaveLevy
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-!
# A weak limit of truncated second moments

Weak convergence provides control of integrals of bounded continuous
functions. To pass a two-sided estimate for a truncated second moment
to the limit, insert a continuous function between two nested cutoffs.
The limiting law need not have zero mass at the endpoints.
-/

@[expose] public section
noncomputable section

open Real Filter Set MeasureTheory
open scoped Topology ENNReal

namespace Kpz.Profile.Frequency

variable {r R : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]

def second (μ : Measure ℝ) (R : ℝ) := ∫ y in Icc (-R) R, y^2 ∂μ

lemma second_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (R : ℝ) :
    Integrable ((Icc (-R) R).indicator (fun y => y^2)) μ := by
  apply (integrable_indicator_iff measurableSet_Icc).mpr
  refine (integrable_const (R^2)).mono' (measurable_id.pow_const (2:ℕ)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg y) (abs_le.mpr hy) 2

def cutoff (r R y : ℝ) := y^2 * (min 1 (max 0 ((R-|y|)/(R-r))))

lemma cutoff_nonneg (r R y : ℝ) : 0 ≤ cutoff r R y := by
  unfold cutoff
  exact mul_nonneg (sq_nonneg _) (le_min zero_le_one (le_max_left _ _))

lemma cutoff_le (hr : r < R) (y : ℝ) :
    cutoff r R y ≤ (Icc (-R) R).indicator (fun y => y^2) y := by
  by_cases hy : y ∈ Icc (-R) R
  · rw [indicator_of_mem hy]
    exact mul_le_of_le_one_right (sq_nonneg _) (min_le_left _ _)
  rw [indicator_of_notMem hy]
  have h : |y| > R := lt_of_not_ge fun h => hy (abs_le.mp h)
  unfold cutoff
  rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) (sub_nonneg.mpr hr.le)),
    min_eq_right zero_le_one,mul_zero]

lemma le_cutoff (hr : r < R) (y : ℝ) :
    (Icc (-r) r).indicator (fun y => y^2) y ≤ cutoff r R y := by
  by_cases hy : y ∈ Icc (-r) r
  · rw [indicator_of_mem hy]
    have h : 1 ≤ (R-|y|)/(R-r) :=
      (le_div_iff₀ (sub_pos.mpr hr)).mpr (by linarith [abs_le.mpr hy])
    unfold cutoff
    rw [min_eq_left (h.trans (le_max_right _ _)),mul_one]
  rw [indicator_of_notMem hy]
  exact cutoff_nonneg _ _ _

lemma cutoff_bound (hr : r < R) (y : ℝ) : ‖cutoff r R y‖ ≤ R^2 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (cutoff_nonneg _ _ _)]
  refine (cutoff_le hr _).trans ?_
  by_cases hy : y ∈ Icc (-R) R
  · rw [indicator_of_mem hy,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg y) (abs_le.mpr hy) 2
  rw [indicator_of_notMem hy]
  exact sq_nonneg _

lemma cutoff_continuous (r R : ℝ) : Continuous (cutoff r R) := by
  unfold cutoff
  fun_prop

lemma cutoff_second (μ : Measure ℝ) [IsFiniteMeasure μ] (hr : r < R) :
    second μ r ≤ (∫ y, cutoff r R y ∂μ) ∧
      (∫ y, cutoff r R y ∂μ) ≤ second μ R := by
  have hi : Integrable (cutoff r R) μ :=
    (integrable_const (R^2)).mono' (cutoff_continuous _ _).aestronglyMeasurable
      (.of_forall (cutoff_bound hr))
  unfold second
  rw [← integral_indicator measurableSet_Icc,← integral_indicator measurableSet_Icc]
  exact ⟨integral_mono (second_integrable _ _) hi (le_cutoff hr),
    integral_mono hi (second_integrable _ _) (cutoff_le hr)⟩

theorem second_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    {P : ι → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    {L U : ℝ → ℝ} (ht : Tendsto P l (𝓝 ν)) (hR : 1 < R)
    (hL : ContinuousAt L R) (hU : ContinuousAt U R)
    (h : ∀ r, 1 < r → ∃ f g : ι → ℝ, Tendsto f l (𝓝 (L r)) ∧ Tendsto g l (𝓝 (U r)) ∧
      ∀ᶠ k in l, f k ≤ second (P k) r ∧ second (P k) r ≤ g k) :
    L R ≤ second ν R ∧ second ν R ≤ U R := by
  have hw (a b : ℝ) (ha : a < b) : Tendsto (fun k => ∫ y, cutoff a b y ∂(P k : Measure ℝ))
      l (𝓝 (∫ y, cutoff a b y ∂(ν : Measure ℝ))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht
      (BoundedContinuousFunction.ofNormedAddCommGroup _ (cutoff_continuous a b) _ (cutoff_bound ha))
  constructor
  · apply le_of_tendsto (hL.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio R)))
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hR)] with r hr hr'
    obtain ⟨f,g,hf,_,hb⟩ := h r hr'
    refine (le_of_tendsto_of_tendsto hf (hw r R hr) ?_).trans (cutoff_second _ hr).2
    filter_upwards [hb] with k hk
    exact hk.1.trans (cutoff_second _ hr).1
  apply ge_of_tendsto (hU.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi R)))
  filter_upwards [self_mem_nhdsWithin] with r hr
  obtain ⟨f,g,_,hg,hb⟩ := h r (hR.trans hr)
  refine (cutoff_second _ hr).1.trans (le_of_tendsto_of_tendsto (hw R r hr) hg ?_)
  filter_upwards [hb] with k hk
  exact (cutoff_second _ hr).2.trans hk.2

end Kpz.Profile.Frequency
