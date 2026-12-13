module

public import Kpz.Profile.WaveStepAverage
public import Kpz.Profile.WaveStepTest

/-!
# Averaging a window across a step

Averaging a shift from zero to a removes both sharp interval edges.
The L² estimate then costs a factor a^(−1/2), uniformly in the location
of the window. At the origin, oddness combines the two integrals.
-/

@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory FourierTransform SchwartzMap
open scoped Topology ENNReal ContDiff

namespace Kpz.Profile.Step

variable {c : ℤ → ℝ} {a b W E : ℝ}

def windowAt (c : ℤ → ℝ) (W a x : ℝ) : ℝ :=
  (∫ u in (0:ℝ)..a, ∑' m : ℤ,
    if x-a+u < m/W ∧ m/W ≤ x+a+u then c m else 0) / a

def window (c : ℤ → ℝ) (W a : ℝ) := windowAt c W a 0

def initial (x : ℝ) : ℝ := if x < 0 then 1 else 0

def shifted (f : ℝ → ℝ) (x : ℝ) := initial x + f x

def shiftedIntegral (f : ℝ → ℝ) (a x : ℝ) :=
  min (x+a) 0 - min x 0 + ∫ y in x..x+a, f y

def windowAverage (f : ℝ → ℝ) (a x : ℝ) :=
  (shiftedIntegral f a (x-a) - shiftedIntegral f a (x+a)) / a

lemma initial_interval (a b : ℝ) : IntervalIntegrable initial volume a b := by
  have he : initial = (Iio (0:ℝ)).indicator (fun _ => 1) := by
    ext x
    simp [initial,indicator]
  rw [he,intervalIntegrable_iff]
  exact IntegrableOn.indicator ((intervalIntegrable_iff (a := a) (b := b)).mp
    intervalIntegrable_const) measurableSet_Iio

lemma initial_primitive (b : ℝ) : (∫ y in (0:ℝ)..b, initial y) = min b 0 := by
  rcases le_total 0 b with h|h
  · have he : (∫ y in (0:ℝ)..b, initial y) = ∫ _ in (0:ℝ)..b, (0:ℝ) := by
      refine intervalIntegral.integral_congr ?_
      rw [uIcc_of_le h]
      exact fun y hy => ite_eq_right (not_lt.mpr hy.1)
    rw [he,min_eq_right h]
    simp
  have he : (∫ y in b..(0:ℝ), initial y) = ∫ _ in b..(0:ℝ), (1:ℝ) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [show ∀ᵐ y : ℝ, y ≠ 0 by simp [ae_iff]] with y hy
    rw [uIoc_of_le h]
    exact fun hx => ite_eq_left (lt_of_le_of_ne hx.2 hy)
  rw [intervalIntegral.integral_symm,he,intervalIntegral.integral_const,smul_eq_mul,min_eq_left h]
  ring

lemma shifted_interval {f : ℝ → ℝ} (hi : Integrable f) (a x : ℝ) :
    IntervalIntegrable (fun u => shifted f (x+u)) volume 0 a := by
  have he := ((initial_interval x (x+a)).add hi.intervalIntegrable).comp_add_left x
  simpa [shifted] using he

lemma shifted_integral {f : ℝ → ℝ} (hi : Integrable f) (a x : ℝ) :
    (∫ u in (0:ℝ)..a, shifted f (x+u)) = shiftedIntegral f a x := by
  rw [intervalIntegral.integral_comp_add_left,add_zero]
  unfold shifted shiftedIntegral
  rw [intervalIntegral.integral_add (initial_interval _ _) hi.intervalIntegrable,
    ← initial_primitive,← initial_primitive,
    intervalIntegral.integral_interval_sub_left (initial_interval _ _) (initial_interval _ _)]

private lemma sum_segment (hc : Summable c) (W x : ℝ) :
    HasSum (fun m : ℤ => c m * segment (m/W) x) (discrete c W x) := by
  apply Summable.hasSum
  refine hc.abs.of_norm_bounded fun m => ?_
  rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (segment_abs _ _)

private lemma half_sum (hc : HasSum c 1) (W x : ℝ) :
    HasSum (fun m : ℤ => if x < m/W then c m else 0) (shifted (discrete c W) x) := by
  have he := (hc.mul_right (initial x)).add (sum_segment hc.summable W x)
  rw [one_mul] at he
  refine he.congr_fun fun m => ?_
  simp only [initial,segment]
  split_ifs <;> ring

lemma window_point (hc : HasSum c 1) (W : ℝ) {l r : ℝ} (hl : l ≤ r) :
    (∑' m : ℤ, if l < m/W ∧ m/W ≤ r then c m else 0) =
      shifted (discrete c W) l - shifted (discrete c W) r := by
  refine HasSum.tsum_eq (((half_sum hc W l).sub (half_sum hc W r)).congr_fun fun m => ?_)
  split_ifs <;> grind

lemma windowAt_eq (hc : HasSum c 1) (hm : Summable fun m : ℤ => |c m| * |(m:ℝ)|)
    (W x : ℝ) (ha : 0 < a) :
    windowAt c W a x = windowAverage (discrete c W) a x := by
  have hi := discrete_integrable hm W
  have he (u : ℝ) := window_point hc W (show x-a+u ≤ x+a+u by linarith)
  unfold windowAt windowAverage
  simp_rw [he]
  rw [intervalIntegral.integral_sub (shifted_interval hi _ _) (shifted_interval hi _ _),
    shifted_integral hi,shifted_integral hi]

lemma interval_error {f : ℝ → ℝ} (h : eLpNorm f (ENNReal.ofReal 2) volume ≤ ENNReal.ofReal E)
    (hE : 0 ≤ E) (hab : a ≤ b) :
    |∫ x in a..b, f x| ≤ √(b-a) * E := by
  let u := (Ioc a b).indicator (fun _ => (1:ℝ))
  have hu : MemLp u (ENNReal.ofReal 2) volume :=
    memLp_indicator_const _ measurableSet_Ioc.nullMeasurableSet _ (.inr (by simp))
  have hf : MemLp f (ENNReal.ofReal 2) volume := h.trans_lt ENNReal.ofReal_lt_top
  have hn : (eLpNorm u (ENNReal.ofReal 2) volume).toReal = √(b-a) := by
    unfold u
    rw [eLpNorm_indicator_const measurableSet_Ioc.nullMeasurableSet (by norm_num)
      ENNReal.ofReal_ne_top,eNorm_one,one_mul,← ENNReal.toReal_rpow,← Measure.real,
      volume_real_Ioc,max_eq_left (sub_nonneg.mpr hab),ENNReal.toReal_ofReal (by norm_num),
      Real.sqrt_eq_rpow]
  have he : (∫ x in a..b, f x) = ∫ x, u x * f x := by
    rw [intervalIntegral.integral_of_le hab,← integral_indicator measurableSet_Ioc]
    exact integral_congr_ae (.of_forall fun x => by
      by_cases hx : x ∈ Ioc a b <;> simp [u,hx])
  rw [he,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    ((pairing_bound Real.HolderConjugate.two_two hu hf).trans ?_)
  rw [hn]
  exact mul_le_mul_of_nonneg_left ((ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal hE)) (Real.sqrt_nonneg _)

def windowLimit (μ : ProbabilityMeasure ℝ) (a : ℝ) : ℝ :=
  1 - (∫ x in (0:ℝ)..(2*a), profile μ x) / a

lemma windowAt_error (hc : HasSum c 1) (hm : Summable fun m : ℤ => |c m| * |(m:ℝ)|)
    (ha : 0 < a) {f : ℝ → ℝ} (hp : Integrable f)
    (h : eLpNorm (discrete c W - f) (ENNReal.ofReal 2) volume ≤ ENNReal.ofReal E)
    (hE : 0 ≤ E) (x : ℝ) :
    |windowAt c W a x - windowAverage f a x| ≤ 2*E / √a := by
  have hi := discrete_integrable hm W
  let e (y : ℝ) := shiftedIntegral (discrete c W) a y - shiftedIntegral f a y
  have he (y : ℝ) : |e y| ≤ √a * E := by
    rw [show e y = ∫ t in y..y+a, (discrete c W - f) t by
      simp only [e,shiftedIntegral,Pi.sub_apply]
      rw [intervalIntegral.integral_sub hi.intervalIntegrable hp.intervalIntegrable]
      ring]
    exact (interval_error h hE (show y ≤ y+a by linarith)).trans_eq (by rw [add_sub_cancel_left])
  have hw : windowAt c W a x - windowAverage f a x = (e (x-a) - e (x+a))/a := by
    rw [windowAt_eq hc hm W x ha]
    unfold windowAverage e
    ring
  rw [hw,abs_div,abs_of_pos ha]
  refine (div_le_div_of_nonneg_right ((abs_sub _ _).trans
    (add_le_add (he _) (he _))) ha.le).trans_eq ?_
  field_simp
  nlinarith [Real.sq_sqrt ha.le]

lemma windowAverage_zero (μ : ProbabilityMeasure ℝ) (ha : 0 < a)
    (hp : Integrable (profile μ)) : windowAverage (profile μ) a 0 = windowLimit μ a := by
  have ho : (∫ x in -a..(0:ℝ), profile μ x) = -(∫ x in (0:ℝ)..a, profile μ x) := by
    have he := intervalIntegral.integral_comp_neg (a := 0) (b := a) (profile μ)
    simp_rw [profile_odd,intervalIntegral.integral_neg,neg_zero] at he
    exact he.symm
  simp only [windowAverage,shiftedIntegral,zero_sub,zero_add,neg_add_cancel,min_self,← two_mul]
  rw [min_eq_left (neg_nonpos.mpr ha.le),min_eq_right (by positivity : 0 ≤ 2*a),
    min_eq_right ha.le,ho,windowLimit,
    ← intervalIntegral.integral_add_adjacent_intervals (hp.intervalIntegrable (a := 0) (b := a))
      (hp.intervalIntegrable (a := a) (b := 2*a))]
  field_simp
  ring

lemma window_error (hc : HasSum c 1) (hm : Summable fun m : ℤ => |c m| * |(m:ℝ)|)
    (ha : 0 < a) (μ : ProbabilityMeasure ℝ) (hp : Integrable (profile μ))
    (h : eLpNorm (discrete c W - profile μ) (ENNReal.ofReal 2) volume ≤ ENNReal.ofReal E)
    (hE : 0 ≤ E) : |window c W a - windowLimit μ a| ≤ 2*E / √a := by
  rw [window,← windowAverage_zero μ ha hp]
  exact windowAt_error hc hm ha hp h hE _

theorem windowLimit_tendsto (μ : ProbabilityMeasure ℝ) :
    Tendsto (windowLimit μ) (𝓝[>] 0) (𝓝 ((μ : Measure ℝ).real {0})) := by
  let M := (μ : Measure ℝ).real ({0}ᶜ)/2
  have h : Tendsto (fun a : ℝ => ∫ x in (0:ℝ)..2, profile μ (a*x)) (𝓝[>] 0)
      (𝓝 (∫ _ in (0:ℝ)..2, M)) := by
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤2)]
    refine tendsto_integral_filter_of_norm_le_const
      (.of_forall fun a => ((profile_measurable μ).comp
        (measurable_const.mul measurable_id)).aestronglyMeasurable)
      ⟨110/π,.of_forall fun _ => .of_forall fun _ => by
        rw [Real.norm_eq_abs];exact profile_bound μ _⟩ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have he : Tendsto (fun a : ℝ => a*x) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · have hh : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        simpa using hh.mul_const x
      filter_upwards [self_mem_nhdsWithin] with a ha
      exact mul_pos ha hx.1
    exact (profile_centre μ).comp he
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at h
  have he : 1 - 2*M = (μ : Measure ℝ).real {0} := by
    unfold M
    rw [measureReal_compl (measurableSet_singleton _),probReal_univ]
    ring
  rw [← he]
  refine (tendsto_const_nhds.sub h).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ha' : 0 < a := ha
  rw [intervalIntegral.integral_comp_mul_left _ ha'.ne',smul_eq_mul,mul_zero,
    mul_comm a,windowLimit,div_eq_inv_mul]

end Kpz.Profile.Step
