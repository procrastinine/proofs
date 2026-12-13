module

public import Quench.Measurement.SourceMeasure

/-!
# Extracting open and closed interval masses, including atoms
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Real
namespace Quench.Thermal.Source

variable {x r a b t y u v : ℝ}

def openZone (a v : ℝ) := {r | height (r-a) < v}

theorem openZone_eq (a : ℝ) (hv : 0 ≤ v) : openZone a v = Ioo (a-age v) (a+age v) := by
  ext r
  rw [openZone,mem_ofPred_eq,← age_lt hv,abs_lt,mem_Ioo]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

def quotient (v u y : ℝ) := (ramp u y - ramp v y)/(u-v)

theorem quotient_bound (v u y : ℝ) : |quotient v u y| ≤ 1 := by
  by_cases h : u = v
  · simp [quotient,h]
  rw [quotient,abs_div,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr h)),one_mul]
  simpa only [ramp,sub_sub_sub_cancel_right] using abs_max_sub_max_le_abs (u-y) (v-y) 0

theorem quotient_one (h : u ≠ v) (hu : y ≤ u) (hv : y ≤ v) : quotient v u y = 1 := by
  rw [quotient,ramp,ramp,max_eq_left (sub_nonneg.mpr hu),max_eq_left (sub_nonneg.mpr hv),
    sub_sub_sub_cancel_right,div_self (sub_ne_zero.mpr h)]

theorem quotient_zero (hu : u ≤ y) (hv : v ≤ y) : quotient v u y = 0 := by
  rw [quotient,ramp,ramp,max_eq_right (sub_nonpos.mpr hu),max_eq_right (sub_nonpos.mpr hv),
    sub_self,zero_div]

variable (μ : Measure ℝ) [IsLocallyFiniteMeasure μ]

theorem ramp_integrable (a v : ℝ) :
    Integrable (fun r => ramp v (height (r-a))) μ := by
  by_cases h : 0 ≤ v
  · have hi : Integrable ((zone a v).indicator (fun _ => v)) μ := by
      rw [zone_eq _ h,integrable_indicator_iff measurableSet_Icc]
      exact integrableOn_const isCompact_Icc.measure_lt_top.ne
    refine hi.mono' (by unfold ramp height; fun_prop) (.of_forall fun r => ?_)
    rw [ramp,norm_of_nonneg (le_max_right _ _)]
    by_cases hr : r ∈ zone a v
    · rw [indicator_of_mem hr]
      exact max_le (sub_le_self _ (height_nonneg _)) h
    rw [indicator_of_notMem hr,max_eq_right (sub_nonpos.mpr (le_of_not_ge hr))]
  have he (r : ℝ) : ramp v (height (r-a)) = 0 :=
    max_eq_right (sub_nonpos.mpr ((le_of_not_ge h).trans (height_nonneg _)))
  simp only [he]
  exact integrable_zero _ _ _

private theorem slope_limit {l : Filter ℝ} [l.IsCountablyGenerated] (a : ℝ) (hv : 0 ≤ v)
    (h : l ≤ 𝓝 v) {s : Set ℝ} (hs : MeasurableSet s)
    (ht : ∀ r, ∀ᶠ u in l, quotient v u (height (r-a)) = s.indicator 1 r) :
    Tendsto (_root_.slope (primitive μ a) v) l (𝓝 (μ.real s)) := by
  let b := zone a (v+1)
  have hi : Integrable (b.indicator (fun _ => (1:ℝ))) μ := by
    rw [show b = _ from zone_eq a (by positivity : 0 ≤ v+1),
      integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const isCompact_Icc.measure_lt_top.ne
  let F := fun u r => quotient v u (height (r-a))
  have hm (u : ℝ) : AEStronglyMeasurable (F u) μ := by
    unfold F quotient ramp height
    fun_prop
  have hb : ∀ᶠ u in l, ∀ᵐ r ∂μ, ‖F u r‖ ≤ b.indicator (fun _ => (1:ℝ)) r := by
    filter_upwards [h (gt_mem_nhds (lt_add_one v))] with u hu
    refine .of_forall fun r => ?_
    rw [Real.norm_eq_abs]
    by_cases hr : r ∈ b
    · rw [indicator_of_mem hr]
      exact quotient_bound _ _ _
    have he : v+1 ≤ height (r-a) := le_of_not_ge hr
    rw [indicator_of_notMem hr]
    simp only [F,quotient_zero (hu.le.trans he) ((lt_add_one v).le.trans he),abs_zero,le_refl]
  have he := tendsto_integral_filter_of_dominated_convergence
    (F := F) (f := s.indicator 1) _ (.of_forall hm) hb hi
    (.of_forall fun r => tendsto_const_nhds.congr' ((ht r).mono fun _ hu => hu.symm))
  rw [integral_indicator_one hs] at he
  refine he.congr fun u => ?_
  rw [slope_def_field]
  unfold F quotient primitive
  rw [integral_div,integral_sub (ramp_integrable μ a u) (ramp_integrable μ a v)]

theorem primitive_right (a : ℝ) (hv : 0 ≤ v) :
    HasDerivWithinAt (primitive μ a) (μ.real (zone a v)) (Ioi v) v := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  refine slope_limit μ a hv nhdsWithin_le_nhds (by rw [zone_eq a hv];exact measurableSet_Icc) ?_
  intro r
  by_cases h : r ∈ zone a v
  · rw [indicator_of_mem h]
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact quotient_one (mem_Ioi.mp hu).ne' ((show height (r-a) ≤ v from h).trans (mem_Ioi.mp hu).le) h
  rw [indicator_of_notMem h]
  have hh : v < height (r-a) := lt_of_not_ge h
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hh)] with u hu
  exact quotient_zero hu.le hh.le

theorem primitive_left (a : ℝ) (hv : 0 ≤ v) :
    HasDerivWithinAt (primitive μ a) (μ.real (openZone a v)) (Iio v) v := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  refine slope_limit μ a hv nhdsWithin_le_nhds (by rw [openZone_eq a hv];exact measurableSet_Ioo) ?_
  intro r
  by_cases h : r ∈ openZone a v
  · rw [indicator_of_mem h]
    have hh : height (r-a) < v := h
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hh)] with u hu hu'
    exact quotient_one (mem_Iio.mp hu).ne hu'.le hh.le
  rw [indicator_of_notMem h]
  have hh : v ≤ height (r-a) := le_of_not_gt h
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact quotient_zero ((mem_Iio.mp hu).le.trans hh) hh

theorem primitive_atom (a : ℝ) :
    HasDerivWithinAt (primitive μ a) (μ.real {a}) (Ioi 0) 0 := by
  simpa only [zone_eq _ le_rfl,age_zero,sub_zero,add_zero,Icc_self] using
    primitive_right μ a (le_refl (0:ℝ))

end Quench.Thermal.Source
end
