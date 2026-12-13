module

public import Kpz.Profile.WaveStepCentre

/-!
# Finite and infinite central slopes

The upper bound for the mixed integral is sufficient for dominated
convergence when the inverse radius has a finite mean. The lower
bound controls each truncated mean from below, so an infinite mean
forces divergence to positive infinity.
-/

@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory FourierTransform SchwartzMap
open scoped Topology ENNReal

namespace Kpz.Profile.Step

variable (μ : ProbabilityMeasure ℝ) {x ω : ℝ}

private def cutoff (n : ℝ) := {ω : ℝ | (radius ω)⁻¹ ≤ n}

private lemma cutoff_measurable (n : ℝ) : MeasurableSet (cutoff n) :=
  measurableSet_le radius_continuous.measurable.inv measurable_const

private lemma cutoff_integrable (n : ℝ) :
    IntegrableOn (fun ω => (radius ω)⁻¹) (cutoff n) (μ : Measure ℝ) := by
  refine (integrable_const n).mono' radius_continuous.measurable.inv.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (cutoff_measurable n)] with ω hω
  rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (radius_nonneg ω))]
  exact hω

private lemma cutoff_large
    (hi : ¬ Integrable (fun ω => (radius ω)⁻¹) (μ : Measure ℝ)) (B : ℝ) :
    ∃ n : ℝ, 1 ≤ n ∧ B < ∫ ω in cutoff n, (radius ω)⁻¹ ∂(μ : Measure ℝ) := by
  have hc : AECover (μ : Measure ℝ) atTop cutoff :=
    ⟨.of_forall fun ω => eventually_ge_atTop ((radius ω)⁻¹),cutoff_measurable⟩
  by_contra! hn
  apply hi
  exact hc.integrable_of_integral_bounded_of_nonneg_ae B (cutoff_integrable μ)
    (.of_forall fun _ => inv_nonneg.mpr (radius_nonneg _))
    ((eventually_ge_atTop 1).mono hn)

private lemma contribution_lower (hx : 0 < x) {n : ℝ} (hn : x*n ≤ 1)
    (hω : ω ∈ cutoff n) : (radius ω)⁻¹ ≤ 1600 * contribution x ω := by
  by_cases h : ω = 0
  · simp [h,contribution_zero,radius_zero]
  have hr := radius_pos h
  have he : x ≤ radius ω := by
    rw [← div_le_one hr,div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left hω hx.le).trans hn
  rw [contribution_eq _ h]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (retained_sign hx ω).1 (by positivity : 0 ≤ 2*x)) (by norm_num))
  field_simp
  linarith

lemma symmetricAverage_nonneg (hx : 0 < x) : 0 ≤ symmetricAverage μ x := by
  rw [← contribution_integral]
  exact integral_nonneg (contribution_nonneg hx)

theorem symmetricAverage_infinite (hi : ¬ Integrable (fun ω => (radius ω)⁻¹) (μ : Measure ℝ)) :
    Tendsto (symmetricAverage μ) (𝓝[>] 0) atTop := by
  refine tendsto_atTop.2 fun B => ?_
  obtain ⟨n,hn,hB⟩ := cutoff_large μ hi (1600*B)
  have hn' : 0 < n := zero_lt_one.trans_le hn
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by positivity : 0 < 1/n))] with x hx hx'
  have he : x*n ≤ 1 := ((lt_div_iff₀ hn').mp hx').le
  have hu := (contribution_integrable μ x).const_mul (1600:ℝ)
  have hh : (∫ ω in cutoff n, (radius ω)⁻¹ ∂(μ : Measure ℝ)) ≤
      ∫ ω, 1600 * contribution x ω ∂(μ : Measure ℝ) := by
    refine le_trans (setIntegral_mono_on (cutoff_integrable μ n) hu.integrableOn
      (cutoff_measurable n) (fun _ hω => contribution_lower hx he hω)) ?_
    exact setIntegral_le_integral hu (.of_forall fun _ => mul_nonneg (by norm_num)
      (contribution_nonneg hx _))
  rw [integral_const_mul,contribution_integral] at hh
  linarith

theorem centre_infinite
    (h : (μ : Measure ℝ) {0} ≠ 0 ∨ ¬ Integrable (fun ω => (radius ω)⁻¹) (μ : Measure ℝ)) :
    Tendsto (fun x => (1-2*profile μ x)/(2*x)) (𝓝[>] 0) atTop := by
  rcases h with h|h
  · have hp : 0 < (μ : Measure ℝ).real {0} :=
      lt_of_le_of_ne measureReal_nonneg (Ne.symm (mt (measureReal_eq_zero_iff
        (by finiteness)).mp h))
    refine tendsto_atTop_mono' _ ?_ (tendsto_inv_nhdsGT_zero.const_mul_atTop
      (show 0 < (μ : Measure ℝ).real {0}/2 by positivity))
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 0 < x := hx
    have hn := symmetricAverage_nonneg μ hx'
    unfold symmetricAverage at hn
    rw [sub_div] at hn
    simpa [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using sub_nonneg.mp hn
  refine tendsto_atTop_mono' _ ?_ (symmetricAverage_infinite μ h)
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact div_le_div_of_nonneg_right (sub_le_self _ measureReal_nonneg)
    (mul_nonneg (by norm_num) (mem_Ioi.mp hx).le)

theorem finite_slope_iff :
    (∃ y, Tendsto (fun x => (1-2*profile μ x)/(2*x)) (𝓝[>] 0) (𝓝 y)) ↔
    (μ : Measure ℝ) {0} = 0 ∧ Integrable (fun ω => (radius ω)⁻¹) (μ : Measure ℝ) := by
  constructor
  · rintro ⟨y,hy⟩
    by_contra! h
    have h' := centre_infinite μ (or_iff_not_imp_left.mpr (fun hn => h (not_not.mp hn)))
    exact not_tendsto_atTop_of_tendsto_nhds hy h'
  rintro ⟨h₀,hi⟩
  exact ⟨_,(centre μ h₀ hi).1⟩

end Kpz.Profile.Step
