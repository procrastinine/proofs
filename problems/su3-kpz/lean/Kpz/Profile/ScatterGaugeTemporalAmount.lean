import Kpz.Profile.ScatterGaugeTemporalAverage

/-!
# Limit of the deterministic shift

For each cutoff the signed residual contributes an exact auxiliary
variance. Rounding the width does not affect its limit in macroscopic
units. The integrable estimate is uniform in the lattice scale.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open scoped ProbabilityTheory NNReal ComplexConjugate
namespace Kpz.Profile.Gauge.Shear
open Scatter Scatter.Cell Cut Contact Contact.Scales Optical

variable {d n m : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {ε η N M T u x t k s B : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
  {C : Cutoff} {a : Fin (d-1)} {p : Place}
  {e : Fin m → ℝ} {i : Fin m}

def scaledVariance (a : Fin (d-1)) (M : ℝ) (p : Place) :=
  markVariance (timeMark a M p)/M^2

def component (C : Cutoff) (a : Fin (d-1)) (M ε s : ℝ) :=
  ∫ p in upper, residual C d ε s p * scaledVariance a M p

lemma width_ratio (hp : p ∈ zone) :
    Tendsto (fun M : ℝ => (⌊M*p.1⌋₊:ℝ)/M) atTop (𝓝 p.1) := by
  have hp' : 0 < p.1 := zone_upper hp
  have ht := tendsto_nat_floor_div_atTop.comp (tendsto_id.atTop_mul_const hp')
  have hu := ht.mul_const p.1
  rw [one_mul] at hu
  refine hu.congr' (Eventually.of_forall fun M => ?_)
  have h : 0 < p.1 := zone_upper hp
  simp only [Function.comp_apply,id_eq,mul_comm M p.1]
  rw [div_mul_eq_div_div,div_right_comm,div_mul_cancel₀ _ h.ne']

lemma scaled_limit (a : Fin (d-1)) (hp : p ∈ zone) :
    Tendsto (fun M : ℝ => scaledVariance a M p) atTop (𝓝 (varianceRatio d (height a)*p.1^2)) := by
  have ht := width_ratio hp
  have hz := tendsto_const_nhds (x := (d:ℝ)) |>.div_atTop (tendsto_id (α := ℝ))
  have hu := (ht.const_mul (varianceRatio d (height a))).mul (hz.add ht)
  rw [zero_add,mul_assoc,←sq] at hu
  refine hu.congr' ?_
  filter_upwards [eventually_ge_atTop (8:ℝ)] with M hM
  rw [id_eq,scaledVariance,mark_variance_eq a hp hM]
  have hm : 0 < M := by linarith
  field_simp

lemma scaled_bound (a : Fin (d-1)) (hp : p ∈ zone) (hM : 8 ≤ M) (hd : (d:ℝ) ≤ M) :
    |scaledVariance a M p| ≤ 20*varianceRatio d (height a) := by
  have ha := a.isLt
  have hg := mark_variance_pos (by omega : 2 ≤ d) (timeMark a M p)
  have hm : 0 < M := by linarith
  rw [scaledVariance,abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
  exact (mark_variance_range a hp hM hd).2

lemma residual_plain (he : 0 < ε) (hε : ε ≤ 1/128) (hs : |s| ≤ 1)
    (C : Cutoff) (d : ℕ) [NeZero d] : IntegrableOn (residual C d ε s) upper := by
  refine (residual_integrable he hε hs C d).mono'
    (residual_measurable C d ε s).aestronglyMeasurable (.of_forall fun p => ?_)
  rw [Real.norm_eq_abs]
  exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by simp))

lemma component_integrable (C : Cutoff) (a : Fin (d-1))
    (he : 0 < ε) (hε : ε ≤ 1/128) (hs : |s| ≤ 1) (hM : 8 ≤ M) (hd : (d:ℝ) ≤ M) :
    IntegrableOn (fun p => residual C d ε s p * scaledVariance a M p) upper := by
  refine ((residual_plain he hε hs C d).abs.mul_const (20*varianceRatio d (height a))).mono'
    ((residual_measurable C d ε s).mul ((measurable_variance a M).div_const _)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurable_upper] with p hp
  rw [Real.norm_eq_abs,abs_mul]
  by_cases h : residual C d ε s p = 0
  · simp [h]
  exact mul_le_mul_of_nonneg_left (scaled_bound a (clipped he hε hs hp h) hM hd) (abs_nonneg _)

theorem component_limit (C : Cutoff) (a : Fin (d-1))
    (he : 0 < ε) (hε : ε ≤ 1/128) (hs : |s| ≤ 1) :
    Tendsto (fun M => component C a M ε s) atTop
      (𝓝 (varianceRatio d (height a)*moment C d ε s)) := by
  have hl := (residual_plain he hε hs C d).abs.mul_const (20*varianceRatio d (height a))
  rw [moment,← integral_const_mul]
  apply tendsto_integral_filter_of_dominated_convergence _ _ _ hl
  · filter_upwards [ae_restrict_mem measurable_upper] with p hp
    by_cases h : residual C d ε s p = 0
    · simp [h]
    rw [show varianceRatio d (height a)*(p.1^2*residual C d ε s p) =
      residual C d ε s p * (varianceRatio d (height a)*p.1^2) by ring]
    exact (scaled_limit a (clipped he hε hs hp h)).const_mul _
  · exact .of_forall fun M => ((residual_measurable C d ε s).mul
      ((measurable_variance a M).div_const _)).aestronglyMeasurable
  filter_upwards [eventually_ge_atTop (8:ℝ),eventually_ge_atTop (d:ℝ)] with M hM hd
  filter_upwards [ae_restrict_mem measurable_upper] with p hp
  rw [Real.norm_eq_abs,abs_mul]
  by_cases h : residual C d ε s p = 0
  · simp [h]
  exact mul_le_mul_of_nonneg_left (scaled_bound a (clipped he hε hs hp h) hM hd) (abs_nonneg _)

end Kpz.Profile.Gauge.Shear
