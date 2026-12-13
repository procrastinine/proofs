module

public import Mbl.Counting.QuasimodeBox
public import Mbl.Counting.Escape.SlidingReal

/-!
# Transfer probabilities under weak convergence of the measured law

Weak convergence at fixed times gives convergence of the triangular
averages against every bounded continuous test. A linear cutoff bounds
the probabilities of two nested closed intervals, so atoms at their
endpoints present no problem.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.QuasimodeBox

open MeasureTheory Filter
open scoped Topology ENNReal BoundedContinuousFunction

variable {V : Type*} {X : V → QuasimodeBox} {l : Filter V}
    {ν : ℝ → Measure ℝ} [∀ t, IsProbabilityMeasure (ν t)] {T r ε : ℝ}

/-- Weak convergence at each fixed time along a volume exhaustion. -/
def Weak (X : V → QuasimodeBox) (l : Filter V) (ν : ℝ → Measure ℝ)
    [∀ t, IsProbabilityMeasure (ν t)] : Prop :=
  ∀ t, Tendsto (fun j => (X j).law t) l (𝓝 (⟨ν t, inferInstance⟩ : ProbabilityMeasure ℝ))

/-- For a sequence of boxes it is enough to test convergence of the
characteristic functions at each fixed angle and time. -/
theorem weak_of_charFun {Y : ℕ → QuasimodeBox}
    (h : ∀ t a, Tendsto (fun n => charFun ((Y n).law t : Measure ℝ) a)
      atTop (𝓝 (charFun (ν t) a))) : Weak Y atTop ν :=
  fun t => ProbabilityMeasure.tendsto_of_tendsto_charFun (h t)

private def ramp (r s : ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => max 0 (min 1 (1-s*(|x|-r))), by fun_prop⟩ 1 (by
      intro x y
      rw [Real.dist_eq, abs_le]
      have h (x : ℝ) : 0 ≤ max 0 (min 1 (1-s*(|x|-r))) ∧
          max 0 (min 1 (1-s*(|x|-r))) ≤ 1 :=
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      dsimp
      constructor <;> linarith [h x,h y])

private lemma ramp_nonneg (r s x : ℝ) : 0 ≤ ramp r s x := le_max_left _ _

private lemma ramp_le (r s x : ℝ) : ramp r s x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma ramp_one {x s : ℝ} (hx : |x| ≤ r) (hs : 0 ≤ s) : ramp r s x = 1 := by
  refine le_antisymm (ramp_le _ _ _) (le_max_of_le_right (le_min le_rfl ?_))
  exact le_sub_iff_add_le.mpr (add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos hs (sub_nonpos.mpr hx)))

private lemma ramp_zero {x s : ℝ} (h : 1 ≤ s*(|x|-r)) : ramp r s x = 0 :=
  le_antisymm (max_le le_rfl ((min_le_right _ _).trans (sub_nonpos.mpr h))) (ramp_nonneg _ _ _)

private lemma ramp_limit (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ) :
    Tendsto (fun n : ℕ => ∫ x, ramp r n x ∂μ) atTop (𝓝 (μ.real {x | |x| ≤ r})) := by
  rw [← integral_indicator_one (measurableSet_le continuous_abs.measurable measurable_const)]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (ramp r n).continuous.aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
  · rw [Real.norm_of_nonneg (ramp_nonneg _ _ _)]
    exact ramp_le _ _ _
  · by_cases h : |x| ≤ r
    · rw [Set.indicator_of_mem h]
      exact tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
        (ramp_one h (Nat.cast_nonneg n)).symm)
    · rw [Set.indicator_of_notMem h]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop (1/(|x|-r)))] with n hn
      exact (ramp_zero ((div_le_iff₀ (sub_pos.mpr (lt_of_not_ge h))).mp hn)).symm

private def tested (ν : ℝ → Measure ℝ) (r t : ℝ) := ∫ x, ramp r 1 x ∂ν t

private lemma sandwich (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ) :
    μ.real {x | |x| ≤ r} ≤ (∫ x, ramp r 1 x ∂μ) ∧
      (∫ x, ramp r 1 x ∂μ) ≤ μ.real {x | |x| ≤ r+1} := by
  have hm (a : ℝ) : MeasurableSet {x : ℝ | |x| ≤ a} :=
    measurableSet_le continuous_abs.measurable measurable_const
  have hi (a : ℝ) : Integrable (({x : ℝ | |x| ≤ a}).indicator (fun _ => (1:ℝ))) μ :=
    (integrable_const _).indicator (hm a)
  rw [← integral_indicator_one (hm r), ← integral_indicator_one (hm (r+1))]
  constructor
  · refine integral_mono (hi r) ((ramp r 1).integrable μ) fun x => ?_
    by_cases hx : |x| ≤ r
    · rw [Set.indicator_of_mem hx, ramp_one hx zero_le_one]
      exact le_rfl
    · rw [Set.indicator_of_notMem hx]
      exact ramp_nonneg _ _ _
  · refine integral_mono ((ramp r 1).integrable μ) (hi (r+1)) fun x => ?_
    by_cases hx : |x| ≤ r+1
    · rw [Set.indicator_of_mem hx]
      exact ramp_le _ _ _
    · rw [Set.indicator_of_notMem hx, ramp_zero (by linarith : 1 ≤ 1*(|x|-r))]

private lemma tested_bounds (t r : ℝ) :
    0 ≤ tested ν r t ∧ tested ν r t ≤ 1 :=
  ⟨measureReal_nonneg.trans (sandwich (ν t) r).1,
    (sandwich (ν t) r).2.trans ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)⟩

variable [l.IsCountablyGenerated]

namespace Weak

variable (h : Weak X l ν)
include h

private lemma test_limit (r T : ℝ) :
    Tendsto (fun j => triangular (tested (fun t => ((X j).law t : Measure ℝ)) r) T)
      l (𝓝 (triangular (tested ν r) T)) := by
  have hw : Continuous (fun t : ℝ => 2*(T-t)/T^2) := by fun_prop
  unfold triangular
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun t : ℝ => |2*(T-t)/T^2|)
    (Eventually.of_forall fun j => (hw.mul ((X j).continuous_integral (ramp r 1))).aestronglyMeasurable)
    (Eventually.of_forall fun j => Eventually.of_forall fun t _ => ?_)
    (hw.abs.intervalIntegrable _ _) (Eventually.of_forall fun t _ => ?_)
  · have hb := tested_bounds (ν := fun t => ((X j).law t : Measure ℝ)) t r
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg hb.1]
    exact mul_le_of_le_one_right (abs_nonneg _) hb.2
  · exact tendsto_const_nhds.mul
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (h t) (ramp r 1))

variable [l.NeBot]

private lemma test_measurable (r s : ℝ) : Measurable (fun t => ∫ x, ramp r s x ∂ν t) := by
  refine measurable_of_tendsto_metrizable' l
    (fun j => ((X j).continuous_integral (ramp r s)).measurable) (tendsto_pi_nhds.mpr fun t => ?_)
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (h t) (ramp r s)

theorem measurable_range (r : ℝ) : Measurable (fun t => (ν t).real {x | |x| ≤ r}) :=
  measurable_of_tendsto_metrizable (fun n => h.test_measurable r n)
    (tendsto_pi_nhds.mpr fun t => ramp_limit (ν t) r)

private lemma test_integrable (r T : ℝ) : IntervalIntegrable
    (fun t => 2*(T-t)/T^2 * tested ν r t) volume 0 T := by
  have hi : IntervalIntegrable (tested ν r) volume 0 T := by
    refine IntervalIntegrable.mono_fun' (g := fun _ => (1 : ℝ)) intervalIntegrable_const
      (h.test_measurable r 1).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    change ‖tested ν r t‖ ≤ 1
    rw [Real.norm_of_nonneg (tested_bounds (ν := ν) t r).1]
    exact (tested_bounds t r).2
  exact hi.continuousOn_mul (by fun_prop)

private lemma range_integrable (r u v : ℝ) :
    IntervalIntegrable (fun t => (ν t).real {x | |x| ≤ r}) volume u v := by
  refine IntervalIntegrable.mono_fun' (g := fun _ => (1 : ℝ)) intervalIntegrable_const
    (h.measurable_range r).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  change ‖(ν t).real {x | |x| ≤ r}‖ ≤ 1
  rw [Real.norm_of_nonneg measureReal_nonneg]
  exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

private lemma sliding_le (hT : 0 < T) (r u : ℝ) : Escape.sliding ν r u T ≤ 1 := by
  have hb := intervalIntegral.integral_mono_on (μ := volume) (show u ≤ u+T by linarith)
    (h.range_integrable r u (u+T)) (intervalIntegrable_const (c := (1:ℝ)))
    (fun _ _ => (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, add_sub_cancel_left] at hb
  exact (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hT.le)).trans_eq (inv_mul_cancel₀ hT.ne')

private lemma le_sliding (hT : 0 < T) (r : ℝ) :
    triangular (tested ν r) T ≤ 2 * ⨆ u, Escape.sliding ν (r+1) u T := by
  have hb : BddAbove (Set.range (fun u => Escape.sliding ν (r+1) u T)) :=
    ⟨1, Set.forall_mem_range.mpr (h.sliding_le hT _)⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_ciSup hb 0) (by norm_num : (0:ℝ) ≤ 2))
  unfold Escape.sliding Escape.moving
  rw [zero_add, ← mul_assoc, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hT.le (h.test_integrable r T)
    ((h.range_integrable (r+1) 0 T).const_mul _) fun t ht => ?_
  have hd : 2*(T-t)/T^2 ≤ 2*T⁻¹ := by
    field_simp
    linarith [ht.1]
  exact mul_le_mul hd (sandwich (ν t) r).2 (tested_bounds _ _).1 (by positivity)

/-- In the escape case at any sufficiently late fixed time scale,
the probability of a bounded transfer is small in all large boxes. -/
theorem small_eventually (hs : Escape.SlidesOut ν) (r : ℝ) (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ᶠ j in l, (X j).p T r < ε := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (hs (r+1)).eventually_lt_const (half_pos hε)] with T hT ht
  have hl : triangular (tested ν r) T < ε :=
    (h.le_sliding hT r).trans_lt (by linarith)
  filter_upwards [(h.test_limit r T).eventually_lt_const hl] with j hj
  refine lt_of_le_of_lt ?_ hj
  refine triangular_mono (inRange_continuous _ _ _ _)
    ((X j).continuous_integral (ramp r 1)) (fun t => ?_) hT
  rw [← (X j).law_inRange]
  exact (sandwich _ _).1

theorem small (hs : Escape.SlidesOut ν) (r : ℝ) (hε : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ ∀ᶠ j in l, (X j).p T r < ε :=
  ((eventually_gt_atTop (0:ℝ)).and (h.small_eventually hs r hε)).exists

/-- Tightness gives a radius independent of time. At each positive
time scale its large transfer tail is small in all large boxes. -/
theorem large (hs : IsTightMeasureSet (Set.range ν)) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ T : ℝ, 0 < T → ∀ᶠ j in l, 1 - ε < (X j).p T R := by
  obtain ⟨A, hA, ha⟩ :=
    (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hs)
      (ENNReal.ofReal (ε/2)) (ENNReal.ofReal_pos.mpr (half_pos hε))
  obtain ⟨a, hbound⟩ := hA.bddAbove_image continuous_abs.continuousOn
  let r := max a 0
  have hr : 0 ≤ r := le_max_right _ _
  have hh (t : ℝ) : 1 - ε/2 ≤ tested ν r t := by
    have hb : (ν t).real Aᶜ ≤ ε/2 := by
      refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top (ha _ (Set.mem_range_self t))).trans_eq
        (ENNReal.toReal_ofReal (half_pos hε).le)
    rw [measureReal_compl hA.measurableSet, probReal_univ] at hb
    refine (le_trans (by linarith : 1-ε/2 ≤ (ν t).real A)
      (measureReal_mono ?_)).trans (sandwich (ν t) r).1
    exact fun x hx => le_trans (hbound (Set.mem_image_of_mem _ hx)) (le_max_left _ _)
  refine ⟨r+1, by positivity, fun T hT => ?_⟩
  have hl : 1 - ε/2 ≤ triangular (tested ν r) T := by
    rw [← Block.triangular_constant hT (1-ε/2)]
    exact intervalIntegral.integral_mono_on hT.le
      ((show Continuous (fun t => 2*(T-t)/T^2 * (1-ε/2)) by fun_prop).intervalIntegrable _ _)
      (h.test_integrable r T) (fun t ht => mul_le_mul_of_nonneg_left (hh t)
        (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr ht.2)) (sq_nonneg _)))
  filter_upwards [(h.test_limit r T).eventually_const_lt
    (show 1 - ε < triangular (tested ν r) T by linarith)] with j hj
  refine hj.trans_le ?_
  refine triangular_mono ((X j).continuous_integral (ramp r 1))
    (inRange_continuous _ _ _ _) (fun t => ?_) hT
  rw [← (X j).law_inRange]
  exact (sandwich _ _).2

end Weak
end Mbl.Counting.QuasimodeBox
