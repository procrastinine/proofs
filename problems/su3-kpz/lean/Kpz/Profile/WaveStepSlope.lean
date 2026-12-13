module

public import Kpz.Profile.WaveStepSlopeValue

/-!
# Tangent of the mixed sine integral

Rescaling each monotone branch gives the same integrable limit.
The contribution from the interval containing the turning point
is cubic in the scale and disappears in the derivative.
-/

@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory FourierTransform SchwartzMap
open scoped Topology ENNReal ContDiff

namespace Kpz.Profile.Step
namespace Sine

variable {z a r b t T : ℝ}

private def envelope (t : ℝ) := if t ≤ 1 then 4 else 5*t^(-2:ℝ)

private def rescaled (a r z : ℝ) := (Ioi (z*r)).indicator (weighted 1 (z*a))

private lemma envelope_integrable : IntegrableOn envelope (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 from zero_le_one)]
  apply IntegrableOn.union
  · refine IntegrableOn.congr_fun (integrableOn_const (C := (4:ℝ))
      (measure_Ioc_lt_top.ne)) ?_ measurableSet_Ioc
    exact fun t ht => (ite_eq_left ht.2).symm
  refine IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1)
    zero_lt_one).const_mul (5:ℝ)) ?_ measurableSet_Ioi
  exact fun t ht => (ite_eq_right (not_le.mpr (mem_Ioi.mp ht))).symm

private lemma weighted_scale (hz : 0 < z) (a t : ℝ) :
    weighted (z^3) a t = z^2 * weighted 1 (z*a) (z*t) := by
  have he : arg (z^3) a t = arg 1 (z*a) (z*t) := by unfold arg; ring
  rw [weighted,weighted,he,weight,weight,show 3*(z*t)+2*(z*a) = z*(3*t+2*a) by ring,mul_pow,
    ← div_div,show z^2 * (2 / z^2 / (3*t+2*a)^2 * sineIntegral (arg 1 (z*a) (z*t))) =
      ((z^2 * (2/z^2)) / (3*t+2*a)^2) * sineIntegral (arg 1 (z*a) (z*t)) by ring,
    mul_div_cancel₀ _ (pow_ne_zero _ hz.ne')]

lemma total_scale (hz : 0 < z) (a r : ℝ) :
    total (z^3) a r/z = total 1 (z*a) (z*r) := by
  rw [total,total]
  simp_rw [weighted_scale hz,integral_const_mul,integral_comp_mul_left_Ioi _ _ hz,smul_eq_mul]
  field_simp

private lemma rescaled_integral (a : ℝ) (hr : 0 ≤ r) (hz : 0 < z) :
    total (z^3) a r/z = ∫ t in Ioi 0, rescaled a r z t := by
  rw [total_scale hz,total,rescaled,setIntegral_indicator measurableSet_Ioi,
    Ioi_inter_Ioi,max_eq_right (by positivity)]

private lemma rescaled_bound (ha : a ≤ 1) (hr : 0 ≤ r+a) (hz : 0 < z) (hz' : z ≤ 1)
    (ht : 0 < t) : ‖rescaled a r z t‖ ≤ envelope t := by
  by_cases h : t ∈ Ioi (z*r)
  · have h₁ : 0 ≤ t + z*a := by nlinarith [mem_Ioi.mp h]
    have h₂ : z*a ≤ 1 := by nlinarith
    rw [rescaled,indicator_of_mem h,Real.norm_eq_abs,
      abs_of_nonneg (weighted_nonneg zero_le_one h₁),envelope]
    split
    · rename_i hl
      convert pointwise zero_le_one h₂ ht.le h₁ hl using 1
      norm_num
    have hw : weight (z*a) t ≤ 2/t^2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ ht.le (by linarith) _)
    refine (weighted_upper zero_le_one h₁).trans
      ((mul_le_mul_of_nonneg_right hw (by norm_num : (0:ℝ) ≤ 32/15)).trans ?_)
    rw [Real.rpow_neg ht.le,Real.rpow_two]
    field_simp
    norm_num
  rw [rescaled,indicator_of_notMem h,norm_zero,envelope]
  split <;> positivity

private lemma rescaled_limit (a r : ℝ) (ht : 0 < t) :
    Tendsto (fun z => rescaled a r z t) (𝓝[>] 0) (𝓝 (weighted 1 0 t)) := by
  have hh : ContinuousAt (fun z => weighted 1 (z*a) t) 0 := by
    unfold weighted weight
    refine ContinuousAt.mul (by fun_prop (disch := simp; positivity))
      (sineIntegral_continuous.continuousAt.comp ?_)
    unfold arg
    fun_prop
  have hh' := hh.continuousWithinAt (s := Ioi (0:ℝ))
  simp only [ContinuousWithinAt,zero_mul] at hh'
  refine hh'.congr' ?_
  have he : ∀ᶠ z in 𝓝[>] (0:ℝ), z*r < t :=
    (((continuous_id.mul continuous_const).continuousAt (x := (0:ℝ))).eventually
      (gt_mem_nhds (by simpa using ht))).filter_mono nhdsWithin_le_nhds
  filter_upwards [he] with z hz
  exact (indicator_of_mem (mem_Ioi.mpr hz) _).symm

lemma total_slope (ha : a ≤ 1) (hr : 0 ≤ r+a) (hr' : 0 ≤ r) :
    Tendsto (fun z => total (z^3) a r/z) (𝓝[>] 0) (𝓝 (Gamma (2/3)/3)) := by
  rw [← total_value,total]
  have he := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioi 0))
    (l := 𝓝[>] (0:ℝ)) (F := rescaled a r) (f := weighted 1 0)
    envelope (.of_forall fun z =>
      ((weighted_measurable 1 (z*a)).indicator measurableSet_Ioi).aestronglyMeasurable)
    (by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with z hz hz'
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact rescaled_bound ha hr hz (mem_Iio.mp hz').le ht)
    envelope_integrable (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact rescaled_limit a r ht)
  exact he.congr' (eventually_mem_nhdsWithin.mono fun _ hz =>
    (rescaled_integral a hr' hz).symm)

lemma centre_slope : Tendsto (fun z : ℝ => centre (z^3)/z) (𝓝[>] 0) (𝓝 0) := by
  have hc : Tendsto (fun z : ℝ => 2*z^2) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun z : ℝ => 2*z^2) := by fun_prop
    simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  refine squeeze_zero_norm' ?_ hc
  filter_upwards [self_mem_nhdsWithin] with z hz
  have h : 0 < z := hz
  rw [Real.norm_eq_abs,abs_div,abs_of_pos h,div_le_iff₀ h]
  exact (centre_small (by positivity : 0 ≤ z^3)).trans_eq (by ring)

end Sine

theorem mixed_slope : Tendsto (fun z : ℝ => mixedLimit z / z) (𝓝[>] 0)
    (𝓝 (Gamma (2/3)/3)) := by
  have hp := Sine.total_slope (a := 1) (r := 0) le_rfl (by norm_num) le_rfl
  have hn := Sine.total_slope (a := -1) (r := 1) (by norm_num) (by norm_num) (by norm_num)
  have h := ((hp.add hn).add Sine.centre_slope).div_const 2
  rw [show (Gamma (2/3)/3+Gamma (2/3)/3+0)/2 = Gamma (2/3)/3 by ring] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [← add_div,← add_div,← Sine.mixed_formula hz]
  ring

end Kpz.Profile.Step
