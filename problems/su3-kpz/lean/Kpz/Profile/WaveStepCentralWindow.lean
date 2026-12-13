module

public import Kpz.Profile.WaveStepDichotomy
public import Kpz.Profile.WaveStepWindow

/-!
# The central value measured with displaced windows

After removing the zero atom, a window of width 2a averages the
symmetric derivative on the interval (0,2a) with weight proportional
to the distance from zero. This preserves both finite and infinite
one-sided limits.
-/

@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory FourierTransform SchwartzMap
open scoped Topology ENNReal

namespace Kpz.Profile.Step

variable (μ : ProbabilityMeasure ℝ) {x ω : ℝ}

def correctedWindow (a : ℝ) := (windowLimit μ a - (μ : Measure ℝ).real {0}) / (2*a)

private def balance (x : ℝ) := 1 - (μ : Measure ℝ).real {0} - 2*profile μ x

private lemma balance_interval (hp : Integrable (profile μ)) (a : ℝ) :
    IntervalIntegrable (balance μ) volume 0 (2*a) :=
  intervalIntegrable_const.sub (hp.intervalIntegrable.const_mul _)

private lemma corrected_eq (hp : Integrable (profile μ)) {a : ℝ} (ha : 0 < a) :
    correctedWindow μ a = (∫ x in (0:ℝ)..2*a, balance μ x) / (4*a^2) := by
  unfold balance correctedWindow windowLimit
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hp.intervalIntegrable.const_mul _),
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul]
  field_simp
  ring

private lemma reference (c : ℝ) {a : ℝ} (ha : 0 < a) :
    (∫ x in (0:ℝ)..2*a, (2*c)*x) / (4*a^2) = c := by
  rw [intervalIntegral.integral_const_mul,integral_id]
  field_simp
  ring

private lemma small_interval {p : ℝ → Prop} (hp : ∀ᶠ x in 𝓝[>] (0:ℝ), p x) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ x ∈ Ioo (0:ℝ) (2*a), p x := by
  obtain ⟨u,hu,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hp
  have hu' := mem_Ioi.mp hu
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by positivity : 0 < u/2))]
    with a ha
  exact fun x hx => hs ⟨hx.1,by linarith [mem_Iio.mp ha,hx.2]⟩

lemma corrected_lower (hp : Integrable (profile μ)) {c : ℝ}
    (h : ∀ᶠ x in 𝓝[>] (0:ℝ), c ≤ symmetricAverage μ x) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), c ≤ correctedWindow μ a := by
  filter_upwards [self_mem_nhdsWithin,small_interval h] with a ha hh
  have ha' : 0 < a := ha
  rw [corrected_eq μ hp ha',← reference c ha']
  refine div_le_div_of_nonneg_right (intervalIntegral.integral_mono_on_of_le_Ioo
    (by positivity) ((continuous_const.mul continuous_id).intervalIntegrable _ _)
    (balance_interval μ hp a) ?_) (by positivity)
  intro x hx
  have he := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) hx.1)).mp (hh x hx)
  unfold balance
  linarith

lemma corrected_upper (hp : Integrable (profile μ)) {c : ℝ}
    (h : ∀ᶠ x in 𝓝[>] (0:ℝ), symmetricAverage μ x ≤ c) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), correctedWindow μ a ≤ c := by
  filter_upwards [self_mem_nhdsWithin,small_interval h] with a ha hh
  have ha' : 0 < a := ha
  rw [corrected_eq μ hp ha',← reference c ha']
  refine div_le_div_of_nonneg_right (intervalIntegral.integral_mono_on_of_le_Ioo
    (by positivity) (balance_interval μ hp a)
    ((continuous_const.mul continuous_id).intervalIntegrable _ _) ?_) (by positivity)
  intro x hx
  have he := (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) hx.1)).mp (hh x hx)
  unfold balance
  linarith

theorem correctedWindow_finite (hp : Integrable (profile μ))
    (hi : Integrable (fun ω => (radius ω)⁻¹) (μ : Measure ℝ)) :
    Tendsto (correctedWindow μ) (𝓝[>] 0) (𝓝 (centreValue μ)) := by
  have he := symmetricAverage_tendsto μ hi
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro c hc
    obtain ⟨y,hy,hy'⟩ := exists_between hc
    exact (corrected_lower μ hp ((he.eventually_const_lt hy').mono
      fun _ h => h.le)).mono fun _ hr => hy.trans_le hr
  intro c hc
  obtain ⟨y,hy,hy'⟩ := exists_between hc
  exact (corrected_upper μ hp ((he.eventually_lt_const hy).mono
    fun _ h => h.le)).mono fun _ hr => hr.trans_lt hy'

theorem correctedWindow_infinite (hp : Integrable (profile μ))
    (hi : ¬ Integrable (fun ω => (radius ω)⁻¹) (μ : Measure ℝ)) :
    Tendsto (correctedWindow μ) (𝓝[>] 0) atTop :=
  tendsto_atTop.mpr fun B => corrected_lower μ hp
    ((symmetricAverage_infinite μ hi).eventually (eventually_ge_atTop B))

end Kpz.Profile.Step
