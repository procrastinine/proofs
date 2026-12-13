module

public import Mbl.Counting.Escape.Angle
public import Mbl.Counting.BlockTrace
public import Mbl.Counting.Record

/-!
# Mass retained at finite real transfer

Take an upper time limit for each fixed closed interval before taking
the supremum over all radii. This definition does not require the
individual indicator probabilities to converge at boundary atoms.
Uniform angle continuity gives one fixed radius at every prescribed
accuracy and makes the retained mass equal to one.
-/

@[expose] public section

noncomputable section

namespace Mbl.Counting.Escape

open MeasureTheory Filter
open scoped Topology ENNReal

variable {ν : ℝ → Measure ℝ} [∀ t, IsProbabilityMeasure (ν t)] {R T : ℝ}

/-- A fixed-range probability in a triangular observation window. -/
def sampledReal (ν : ℝ → Measure ℝ) (T R : ℝ) :=
  triangular (fun t => (ν t).real {x | |x| ≤ R}) T

/-- Upper limiting mass at finite transfer, with the radius chosen
independently of the observation time. -/
def retained (ν : ℝ → Measure ℝ) :=
  ⨆ R : ℝ, limsup (fun T => sampledReal ν T R) atTop

variable (hν : Measurable ν)

include hν

omit [∀ t, IsProbabilityMeasure (ν t)] in
theorem measurable_range (R : ℝ) :
    Measurable (fun t => (ν t).real {x | |x| ≤ R}) :=
  ((Measure.measurable_coe (measurableSet_le continuous_abs.measurable measurable_const)).comp
    hν).ennreal_toReal

private theorem integrable_range (T R : ℝ) : IntervalIntegrable
    (fun t => 2*(T-t)/T^2 * (ν t).real {x | |x| ≤ R}) volume 0 T := by
  have hi : IntervalIntegrable (fun t => (ν t).real {x | |x| ≤ R}) volume 0 T := by
    refine IntervalIntegrable.mono_fun' (g := fun _ => (1 : ℝ)) intervalIntegrable_const
      (measurable_range hν R).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    change ‖(ν t).real {x | |x| ≤ R}‖ ≤ 1
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  exact hi.continuousOn_mul (by fun_prop)

theorem sampledReal_bound (hT : 0 < T) {b : ℝ}
    (hb : ∀ t, b ≤ (ν t).real {x | |x| ≤ R}) :
    b ≤ sampledReal ν T R ∧ sampledReal ν T R ≤ 1 := by
  have hi (c : ℝ) : IntervalIntegrable (fun t => 2*(T-t)/T^2 * c) volume 0 T :=
    (show Continuous (fun t : ℝ => 2*(T-t)/T^2 * c) by fun_prop).intervalIntegrable _ _
  have hn (t : ℝ) (ht : t ∈ Set.Icc 0 T) : 0 ≤ 2*(T-t)/T^2 :=
    div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr ht.2)) (sq_nonneg _)
  constructor
  · rw [← Block.triangular_constant hT b]
    exact intervalIntegral.integral_mono_on hT.le (hi b) (integrable_range hν T R)
      fun t ht => mul_le_mul_of_nonneg_left (hb t) (hn t ht)
  · rw [← Block.triangular_constant hT 1]
    exact intervalIntegral.integral_mono_on hT.le (integrable_range hν T R) (hi 1)
      fun t ht => mul_le_mul_of_nonneg_left
        ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ) (hn t ht)

private theorem upper (R : ℝ) :
    IsBoundedUnder (· ≤ ·) atTop (fun T => sampledReal ν T R) :=
  isBoundedUnder_of_eventually_le ((eventually_gt_atTop (0:ℝ)).mono fun _ ht =>
    (sampledReal_bound hν ht (R := R) (fun _ => measureReal_nonneg)).2)

theorem limsup_bound (R : ℝ) :
    0 ≤ limsup (fun T => sampledReal ν T R) atTop ∧
      limsup (fun T => sampledReal ν T R) atTop ≤ 1 := by
  have hb : ∀ᶠ T in atTop, 0 ≤ sampledReal ν T R ∧ sampledReal ν T R ≤ 1 :=
    (eventually_gt_atTop (0:ℝ)).mono fun _ ht =>
      sampledReal_bound hν ht (fun _ => measureReal_nonneg)
  have hl : IsBoundedUnder (· ≥ ·) atTop (fun T => sampledReal ν T R) :=
    ⟨0,hb.mono fun _ ht => ht.1⟩
  exact ⟨le_limsup_of_frequently_le (hb.mono fun _ ht => ht.1).frequently (upper hν R),
    limsup_le_of_le hl.isCoboundedUnder_le (hb.mono fun _ ht => ht.2)⟩

theorem limsup_le_retained (R : ℝ) :
    limsup (fun T => sampledReal ν T R) atTop ≤ retained ν :=
  le_ciSup (f := fun r => limsup (fun T => sampledReal ν T r) atTop)
    ⟨1,by rintro _ ⟨r,rfl⟩; exact (limsup_bound hν r).2⟩ R

theorem retained_nonneg : 0 ≤ retained ν :=
  (limsup_bound hν 0).1.trans (limsup_le_retained hν 0)

theorem retained_le_one : retained ν ≤ 1 :=
  ciSup_le fun R => (limsup_bound hν R).2

/-- A single finite range achieves any requested probability below
one for all positive window lengths. -/
theorem high_of_angle (hc : AngleContinuous ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ T : ℝ, 0 < T → 1-ε ≤ sampledReal ν T R := by
  obtain ⟨R,hR,hh⟩ := range_of_angle hc ε hε
  exact ⟨R,hR,fun _ ht => (sampledReal_bound hν ht (fun t => (hh t).le)).1⟩

theorem retained_of_angle (hc : AngleContinuous ν) : retained ν = 1 := by
  refine le_antisymm (retained_le_one hν) (le_of_not_gt fun hl => ?_)
  obtain ⟨R,_,hp⟩ := high_of_angle hν hc (half_pos (sub_pos.mpr hl))
  have ha := le_limsup_of_frequently_le
    ((eventually_gt_atTop (0:ℝ)).mono hp).frequently (upper hν R)
  linarith [limsup_le_retained hν R]

/-- At retained mass zero the triangular probabilities actually
converge to zero for each fixed range. -/
theorem escape_of_zero (hz : retained ν = 0) (R : ℝ) :
    Tendsto (fun T => sampledReal ν T R) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun r hr => ?_,fun r hr => ?_⟩
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
    exact hr.trans_le (sampledReal_bound hν ht (fun _ => measureReal_nonneg)).1
  exact eventually_lt_of_limsup_lt
    (((limsup_le_retained hν R).trans_eq hz).trans_lt hr) (upper hν R)

/-- Uniform continuity whenever positive mass remains rules out
partial retention. -/
theorem real_dichotomy (hc : 0 < retained ν → AngleContinuous ν) :
    (retained ν = 0 ∧ ∀ R : ℝ, Tendsto (fun T => sampledReal ν T R) atTop (𝓝 0)) ∨
    (retained ν = 1 ∧ IsTightMeasureSet (Set.range ν)) := by
  rcases (retained_nonneg hν).eq_or_lt with h | h
  · exact Or.inl ⟨h.symm,escape_of_zero hν h.symm⟩
  · exact Or.inr ⟨retained_of_angle hν (hc h),tight_of_angle (hc h)⟩

/-- Positivity of the retained mass can be witnessed on a single
fixed range, without passing a supremum through a limit. -/
theorem retained_pos_iff :
    0 < retained ν ↔ ∃ R : ℝ, 0 < limsup (fun T => sampledReal ν T R) atTop := by
  constructor
  · intro h
    by_contra! hn
    exact h.not_ge (ciSup_le hn)
  · rintro ⟨R,h⟩
    exact h.trans_le (limsup_le_retained hν R)

universe u

/-- A positive fixed-range seed suffices for permanent spin memory
given the angle implication and the two-measurement hypotheses. -/
theorem real_seed {B m : ℝ} {M : ℝ → ℝ}
    (hc : 0 < retained ν → AngleContinuous ν)
    (hB : 0 ≤ B) (hB₂ : 2 ≤ B^2)
    (hw : ∀ᶠ T in atTop, Retention.Window.{u} B (sampledReal ν T) (M T))
    (hM : Tendsto M atTop (𝓝 m))
    (hs : 0 < limsup (fun T => sampledReal ν T R) atTop) :
    IsTightMeasureSet (Set.range ν) ∧ 0 < m := by
  have ha := hc (hs.trans_le (limsup_le_retained hν R))
  obtain ⟨r,hr,hp⟩ := high_of_angle hν ha (show (0 : ℝ) < 1/4 by norm_num)
  refine ⟨tight_of_angle ha,Retention.record hB hB₂ hr.le
    (show (0 : ℝ) < 1/4 by norm_num) hw hM ?_⟩
  exact (eventually_gt_atTop (0:ℝ)).frequently.mono fun t ht => by linarith [hp t ht]

end Mbl.Counting.Escape
