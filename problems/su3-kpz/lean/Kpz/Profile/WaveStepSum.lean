module

public import Kpz.Profile.WaveStepSegment

/-!
# Summing displaced steps

A summable charge response with a finite first absolute moment produces
an integrable, bounded step. Its value at a lattice edge follows from
the half-open convention for the elementary segments.
-/

@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory FourierTransform SchwartzMap
open scoped Topology ENNReal ContDiff

namespace Kpz.Profile.Step

variable {c : ℤ → ℝ} {W : ℝ}

def discrete (c : ℤ → ℝ) (W x : ℝ) : ℝ := ∑' m : ℤ, c m * segment (m/W) x

lemma discrete_floor (hc : HasSum c 1) (hW : 0 < W) (x : ℝ) :
    discrete c W x = (∑' m : ℤ, if ⌊W*x⌋ < m then c m else 0) - (if x < 0 then 1 else 0) := by
  have h₁ : Summable fun m : ℤ => if ⌊W*x⌋ < m then c m else 0 := by
    refine (hc.summable.indicator (Ioi ⌊W*x⌋)).congr fun m => ?_
    simp [Set.indicator]
  have h₂ := hc.mul_right (if x < 0 then (1:ℝ) else 0)
  rw [one_mul] at h₂
  apply HasSum.tsum_eq
  refine (h₁.hasSum.sub h₂).congr_fun fun m => ?_
  simp only [segment,mul_sub,lt_div_iff₀ hW,Int.floor_lt,mul_comm x W]
  split_ifs <;> ring

lemma discrete_bound (hc : Summable c) (W x : ℝ) :
    ‖discrete c W x‖ ≤ ∑' m : ℤ, |c m| := by
  have h (m : ℤ) : ‖c m * segment (m/W) x‖ ≤ |c m| := by
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (segment_abs _ _)
  have hs := (hc.abs.of_norm_bounded h).norm
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum h hc.abs)

lemma sum_integrable {μ : Measure ℝ} {f : ℤ → ℝ → ℝ} (hi : ∀ m, Integrable (f m) μ)
    (hs : Summable fun m => ∫ x, ‖f m x‖ ∂μ) :
    Integrable (fun x => ∑' m, f m x) μ := by
  refine ⟨AEStronglyMeasurable.tsum (fun m => (hi m).aestronglyMeasurable),?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  refine lt_of_le_of_lt (lintegral_mono (fun x => eNorm_tsum_le_tsum_eNorm)) ?_
  rw [lintegral_tsum (fun m => (hi m).aestronglyMeasurable.eNorm)]
  simp_rw [← fun m => ofReal_integral_norm_eq_lintegral_eNorm (hi m)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg (fun _ => norm_nonneg _)) hs]
  exact ENNReal.ofReal_lt_top

lemma discrete_integrable (hc : Summable fun m : ℤ => |c m| * |(m:ℝ)|) (W : ℝ) :
    Integrable (discrete c W) := by
  refine sum_integrable (f := fun m x => c m * segment (m/W) x)
    (fun m => (segment_integrable _).const_mul _) ?_
  simp_rw [norm_mul,integral_const_mul,segment_integral,Real.norm_eq_abs,abs_div,← mul_div_assoc]
  exact hc.div_const _

lemma discrete_memLp (hc : Summable c) (hm : Summable fun m : ℤ => |c m| * |(m:ℝ)|) (W : ℝ) :
    MemLp (fun x => (discrete c W x : ℂ)) 2 := by
  have hi : Integrable (fun x => (discrete c W x : ℂ)) := (discrete_integrable hm W).ofReal
  rw [memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable]
  refine (hi.norm.const_mul (∑' m : ℤ, |c m|)).mono'
    (by simp_rw [sq]; exact hi.norm.aestronglyMeasurable.mul hi.norm.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _),Complex.norm_real,sq]
  exact mul_le_mul_of_nonneg_right (discrete_bound hc W x) (norm_nonneg _)

lemma discrete_transform_sum (hm : Summable fun m : ℤ => |c m| * |(m:ℝ)|) (W ξ : ℝ) :
    HasSum (fun m : ℤ => (c m : ℂ) * 𝓕⁻ (fun x => (segment (m/W) x : ℂ)) ξ)
      (𝓕⁻ (fun x => (discrete c W x : ℂ)) ξ) := by
  let K (x : ℝ) := Complex.exp ((angular ξ * x : ℝ) * Complex.I)
  let F (m : ℤ) (x : ℝ) : ℂ := K x * ((c m : ℂ) * segment (m/W) x)
  have hn (m : ℤ) (x : ℝ) : ‖F m x‖ = |c m| * ‖segment (m/W) x‖ := by
    simp only [F,K,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  have hc : Continuous K := by unfold K; fun_prop
  have hi (m : ℤ) : Integrable (F m) := by
    have hu : Integrable (fun x => (segment (m/W) x : ℂ)) := (segment_integrable (m/W)).ofReal
    exact ((segment_integrable (m/W)).norm.const_mul |c m|).mono'
      (hc.aestronglyMeasurable.mul (hu.const_mul (c m : ℂ)).aestronglyMeasurable)
      (.of_forall fun x => (hn m x).le)
  have hs : Summable fun m => ∫ x, ‖F m x‖ := by
    simp_rw [hn,integral_const_mul,segment_integral,abs_div,← mul_div_assoc]
    exact hm.div_const _
  have ha := hasSum_integral_of_summable_integral_norm hi hs
  have he : 𝓕⁻ (fun x => (discrete c W x : ℂ)) ξ = ∫ x, ∑' m, F m x := by
    rw [inverse_integral]
    apply integral_congr_ae
    filter_upwards with x
    rw [discrete,Complex.ofReal_tsum,← tsum_mul_left]
    exact tsum_congr fun m => by rw [Complex.ofReal_mul (c m)]
  rw [he]
  refine ha.congr_fun fun m => ?_
  rw [inverse_integral,← integral_const_mul]
  exact integral_congr_ae (.of_forall fun x => mul_left_comm _ _ _)

theorem discrete_transform (hc : HasSum c 1)
    (hm : Summable fun m : ℤ => |c m| * |(m:ℝ)|) (he : ∀ m, c (-m) = c m)
    (W : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    𝓕⁻ (fun x => (discrete c W x : ℂ)) ξ =
      Complex.I * ((1 - ∑' m : ℤ, cos (angular ξ/W * m) * c m) / angular ξ : ℝ) := by
  have h₁ := discrete_transform_sum hm W ξ
  have h₂ := (Equiv.neg ℤ).hasSum_iff.mpr h₁
  have ht : Summable (fun m : ℤ => cos (angular ξ/W * m) * c m) := by
    refine hc.summable.abs.of_norm_bounded fun m => ?_
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)
  have ha := ((Complex.hasSum_ofReal.mpr (hc.sub ht.hasSum)).mul_left
    (2 * Complex.I / (angular ξ : ℂ)))
  have hb := (h₁.add h₂).unique (ha.congr_fun (g := fun m : ℤ =>
    (c m : ℂ) * 𝓕⁻ (fun x => (segment (m/W) x : ℂ)) ξ +
    (c (-m) : ℂ) * 𝓕⁻ (fun x => (segment ((-m:ℤ)/W) x : ℂ)) ξ) (by
      intro m
      rw [he,Int.cast_neg,neg_div,← mul_add,segment_transform_pair hξ,
        show angular ξ * ((m:ℝ)/W) = angular ξ/W * m by ring]
      push_cast
      ring))
  push_cast at hb ⊢
  linear_combination (norm := ring_nf) hb / 2

end Kpz.Profile.Step
