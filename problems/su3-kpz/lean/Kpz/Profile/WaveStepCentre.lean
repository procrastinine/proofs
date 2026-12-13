module

public import Kpz.Profile.WaveStepSlope
public import Kpz.Profile.WaveStepOrientation

/-!
# The slope at the centre of the step

Subtract the mass at frequency zero before taking the symmetric
average. A finite inverse radius moment suffices for a finite slope,
even if the frequency measure has atoms.
-/

@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory FourierTransform SchwartzMap
open scoped Topology ENNReal

namespace Kpz.Profile.Step

variable (μ : ProbabilityMeasure ℝ) {x ω : ℝ}

def centreValue := Gamma (2/3) / (3*π) * ∫ ω, (radius ω)⁻¹ ∂(μ : Measure ℝ)

def symmetricAverage (x : ℝ) :=
  (1 - 2*profile μ x - (μ : Measure ℝ).real {0}) / (2*x)

def contribution (x ω : ℝ) :=
  (retained x ω - ({0} : Set ℝ).indicator (fun _ => (1:ℝ)) ω) / (2*x)

lemma contribution_zero (x : ℝ) : contribution x 0 = 0 := by
  simp [contribution,retained_atom]

lemma contribution_eq (x : ℝ) (hω : ω ≠ 0) :
    contribution x ω = retained x ω / (2*x) := by
  simp [contribution,hω]

lemma contribution_nonneg (hx : 0 < x) (ω : ℝ) : 0 ≤ contribution x ω := by
  by_cases h : ω = 0
  · simp [h,contribution_zero]
  have hr := radius_pos h
  rw [contribution_eq _ h]
  exact div_nonneg (le_trans (by positivity) (retained_sign hx ω).1) (by positivity)

lemma contribution_integrable (x : ℝ) : Integrable (contribution x) (μ : Measure ℝ) :=
  ((retained_integrable μ x).sub' ((integrable_const 1).indicator
    (measurableSet_singleton 0))).div_const _

lemma contribution_integral (x : ℝ) :
    (∫ ω, contribution x ω ∂(μ : Measure ℝ)) = symmetricAverage μ x := by
  unfold contribution symmetricAverage
  rw [integral_div,integral_sub (retained_integrable μ x)
    ((integrable_const 1).indicator (measurableSet_singleton 0)),
    retained_average,integral_indicator_const _ (measurableSet_singleton 0),smul_eq_mul,mul_one]

lemma contribution_bound (hx : 0 < x) (ω : ℝ) :
    ‖contribution x ω‖ ≤ (7/π) * (radius ω)⁻¹ := by
  by_cases hω : ω = 0
  · simp [hω,contribution_zero,radius_zero]
  rw [Real.norm_eq_abs,abs_of_nonneg (contribution_nonneg hx _),contribution_eq _ hω,
    div_le_iff₀ (by positivity)]
  exact (retained_linear hx hω).trans_eq (by ring)

lemma contribution_tendsto (ω : ℝ) :
    Tendsto (fun x => contribution x ω) (𝓝[>] 0)
      (𝓝 (Gamma (2/3)/(3*π) * (radius ω)⁻¹)) := by
  by_cases hω : ω = 0
  · simp [hω,contribution_zero,radius_zero]
  have hr := radius_pos hω
  have ht : Tendsto (fun x => x / radius ω) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0)).div_const (radius ω))
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact div_pos hx hr
  have he := ((mixed_slope.comp ht).div_const π).mul_const (radius ω)⁻¹
  rw [div_div] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 0 < x := hx
  rw [contribution_eq _ hω,retained_eq hx' hω]
  simp only [Function.comp_def]
  field_simp

theorem symmetricAverage_tendsto (hi : Integrable (fun ω => (radius ω)⁻¹) (μ : Measure ℝ)) :
    Tendsto (symmetricAverage μ) (𝓝[>] 0) (𝓝 (centreValue μ)) := by
  rw [centreValue,← integral_const_mul]
  have he := tendsto_integral_filter_of_dominated_convergence (μ := (μ : Measure ℝ))
    (l := 𝓝[>] (0:ℝ)) (F := contribution)
    (fun ω => 7/π * (radius ω)⁻¹)
    (.of_forall fun x => (contribution_integrable μ x).aestronglyMeasurable)
    (by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact .of_forall (contribution_bound hx))
    (hi.const_mul _) (.of_forall contribution_tendsto)
  exact he.congr' (.of_forall (contribution_integral μ))

lemma centreValue_pos (h₀ : (μ : Measure ℝ) {0} = 0)
    (hi : Integrable (fun ω => (radius ω)⁻¹) (μ : Measure ℝ)) : 0 < centreValue μ := by
  have hg := Gamma_pos_of_pos (by norm_num : (0:ℝ)<2/3)
  have hn : 0 ≤ (fun ω => (radius ω)⁻¹) := fun ω => inv_nonneg.mpr (radius_nonneg _)
  refine mul_pos (by positivity) ((integral_pos_iff_support_of_nonneg hn hi).mpr ?_)
  have he : Function.support (fun ω => (radius ω)⁻¹) = ({0}ᶜ : Set ℝ) := by
    ext ω
    simp only [Function.mem_support,mem_compl_iff,mem_singleton_iff]
    by_cases h : ω = 0
    · simp [h,radius_zero]
    exact iff_of_true (inv_pos.mpr (radius_pos h)).ne' h
  rw [he,measure_compl (measurableSet_singleton 0) (by finiteness),h₀,tsub_zero,measure_univ]
  exact zero_lt_one

/-- The symmetric derivative agrees with the central density whenever
the zero atom vanishes and the inverse radius is integrable. -/
theorem centre (h₀ : (μ : Measure ℝ) {0} = 0)
    (hi : Integrable (fun ω => (radius ω)⁻¹) (μ : Measure ℝ)) :
    Tendsto (fun x => (1-2*profile μ x) / (2*x)) (𝓝[>] 0) (𝓝 (centreValue μ)) ∧
    0 < centreValue μ := by
  have he : (μ : Measure ℝ).real {0} = 0 := (measureReal_eq_zero_iff (by finiteness)).mpr h₀
  refine ⟨(symmetricAverage_tendsto μ hi).congr' ?_,centreValue_pos μ h₀ hi⟩
  exact .of_forall fun x => by simp [symmetricAverage,he]

end Kpz.Profile.Step
