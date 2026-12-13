module

public import Mbl.LateTime.Invariant

/-!
# Upper density of exceptional times

All bounds are for the upper limit of the fraction of an initial
time interval. No limiting density or regularity of the exceptional
set is required.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Finset
open scoped Topology

namespace Mbl.LateTime

def timeFraction (F : Set ℝ) (T : ℝ) : ℝ := T⁻¹ * volume.real (F ∩ Set.Icc (0:ℝ) T)

def upperDensity (F : Set ℝ) : ℝ := limsup (timeFraction F) atTop

lemma timeFraction_mono {F G : Set ℝ} (h : F ⊆ G) {T : ℝ} (hT : 0 < T) :
    timeFraction F T ≤ timeFraction G T := by
  unfold timeFraction
  exact mul_le_mul_of_nonneg_left (measureReal_mono (Set.inter_subset_inter h (Set.Subset.refl _))
    (ne_top_of_le_ne_top (measure_Icc_lt_top.ne) (measure_mono Set.inter_subset_right)))
    (by positivity)

lemma density_le_iff {F : Set ℝ} {C : ℝ} :
    upperDensity F ≤ C ↔ ∀ b, C < b → ∀ᶠ T in atTop, timeFraction F T < b := by
  apply limsup_le_iff
  · apply isCoboundedUnder_le_of_eventually_le _ (x := 0)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    exact mul_nonneg (by positivity) measureReal_nonneg
  · apply isBoundedUnder_of_eventually_le (a := 1)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    apply (timeFraction_mono (Set.subset_univ _) hT).trans
    simp [timeFraction, Real.volume_real_Icc, max_eq_left hT.le, hT.ne']

theorem upperDensity_mono {F G : Set ℝ} (h : F ⊆ G) : upperDensity F ≤ upperDensity G := by
  refine density_le_iff.mpr fun b hb => ?_
  filter_upwards [density_le_iff.mp (le_refl (upperDensity G)) b hb,
    eventually_gt_atTop (0:ℝ)] with T ht hT
  exact (timeFraction_mono h hT).trans_lt ht

theorem upperDensity_union (F G : Set ℝ) :
    upperDensity (F ∪ G) ≤ upperDensity F + upperDensity G := by
  refine density_le_iff.mpr fun b hb => ?_
  let ε := (b - (upperDensity F + upperDensity G)) / 2
  have he : 0 < ε := half_pos (sub_pos.mpr hb)
  filter_upwards [density_le_iff.mp (le_refl (upperDensity F)) (upperDensity F + ε)
    (lt_add_of_pos_right _ he), density_le_iff.mp (le_refl (upperDensity G))
    (upperDensity G + ε) (lt_add_of_pos_right _ he), eventually_gt_atTop (0:ℝ)]
    with T hf hg hT
  have hu : timeFraction (F ∪ G) T ≤ timeFraction F T + timeFraction G T := by
    rw [timeFraction, Set.union_inter_distrib_right, timeFraction, timeFraction, ← mul_add]
    exact mul_le_mul_of_nonneg_left (measureReal_union_le _ _) (by positivity)
  unfold ε at hf hg
  linarith

theorem upperDensity_biUnion {α : Type*} (K : Finset α) (F : α → Set ℝ) :
    upperDensity (⋃ i ∈ K, F i) ≤ ∑ i ∈ K, upperDensity (F i) := by
  classical
  induction K using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, sum_empty]
    exact density_le_iff.mpr fun b hb => Eventually.of_forall fun T => by
      simpa [timeFraction] using hb
  | @insert a K ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (upperDensity_union _ _).trans (add_le_add le_rfl ih)

theorem fraction_markov {F : Set ℝ} {G : ℝ → ℝ} (hg : Continuous G)
    (hn : ∀ t, 0 ≤ G t) (h : ∀ t ∈ F, 1 ≤ G t) {T : ℝ} (hT : 0 < T) :
    timeFraction F T ≤ mean G T := by
  rw [timeFraction, mean, smul_eq_mul, intervalIntegral.integral_of_le hT.le,
    ← integral_Icc_eq_integral_Ioc, ← measureReal_restrict_apply' measurableSet_Icc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hi : Integrable G (volume.restrict (Set.Icc 0 T)) := hg.integrableOn_Icc
  have hh := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hn) hi 1
  rw [one_mul] at hh
  exact (measureReal_mono (show F ⊆ {x | 1 ≤ G x} from h)).trans hh

theorem density_markov {F : Set ℝ} {G Y : ℝ → ℝ} {C : ℝ} (hg : Continuous G)
    (hn : ∀ t, 0 ≤ G t) (h : ∀ t ∈ F, 1 ≤ G t)
    (hm : HasMean (fun t => G t - Y t) 0) (hy : ∀ t, Y t ≤ C) :
    upperDensity F ≤ C := by
  have hc : Continuous Y := by
    rw [show Y = G - (fun t => G t - Y t) from funext fun t => by simp]
    exact hg.sub hm.continuous
  refine density_le_iff.mpr fun b hb => ?_
  filter_upwards [hm.tendsto.eventually (gt_mem_nhds (sub_pos.mpr hb)),
    eventually_gt_atTop (0:ℝ)] with T ht hT
  have hy' : mean Y T ≤ C := by
    rw [mean, smul_eq_mul]
    apply (inv_mul_le_iff₀ hT).mpr
    have hh := intervalIntegral.integral_mono_on (μ := volume) hT.le (hc.intervalIntegrable 0 T)
      (intervalIntegrable_const (c := C)) (fun t _ => hy t)
    simpa using hh
  have he : mean (fun t => G t - Y t) T = mean G T - mean Y T := by
    rw [mean, mean, mean, intervalIntegral.integral_sub (hg.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _), smul_sub]
  rw [he] at ht
  linarith [fraction_markov hg hn h hT]

end Mbl.LateTime
