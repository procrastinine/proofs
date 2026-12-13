module

public import Quench.Thermal.Trace

/-!
# Euclidean harmonics of a positive cosine spectrum

The zero harmonic is the total mass. At positive integer m the harmonic
integrates E²/(E²+m²), from which one obtains both tightness at high
frequencies and a bound on oscillations of the response.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology

namespace Quench.Thermal

def kernel (m : ℕ) (E : ℝ) := if m = 0 then 1 else E^2 / (E^2 + (m:ℝ)^2)

def reading (μ : Measure ℝ) (m : ℕ) := ∫ E, kernel m E ∂μ

def cosine (μ : Measure ℝ) (t : ℝ) := ∫ E, Real.cos (E*t) ∂μ

theorem kernel_bounds (m : ℕ) (E : ℝ) : 0 ≤ kernel m E ∧ kernel m E ≤ 1 := by
  unfold kernel
  split_ifs with hm
  · exact ⟨zero_le_one,le_rfl⟩
  · exact ⟨by positivity, (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (sq_nonneg _))⟩

theorem kernel_continuous (m : ℕ) : Continuous (kernel m) := by
  unfold kernel
  by_cases hm : m = 0
  · simpa only [ite_eq_left hm] using (continuous_const : Continuous (fun _ : ℝ => (1:ℝ)))
  · simp only [ite_eq_right hm]
    exact (continuous_id.pow 2).div ((continuous_id.pow 2).add continuous_const) (fun _ => by positivity)

theorem kernel_tail {m : ℕ} {E : ℝ} (hE : (m:ℝ) ≤ |E|) : 1 ≤ 2 * kernel m E := by
  by_cases hm : m = 0
  · simp [kernel,hm]
  have h := pow_le_pow_left₀ (Nat.cast_nonneg m) hE 2
  rw [sq_abs] at h
  rw [kernel,ite_eq_right hm,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith

theorem laplace_cosine {r : ℝ} (hr : 0 < r) (E : ℝ) :
    (∫ t in Ioi (0:ℝ), decay r t * Real.cos (E*t)) = r / (E^2 + r^2) := by
  let z : ℂ := ⟨-r,E⟩
  have hz : z.re < 0 := neg_lt_zero.mpr hr
  have h := integral_re (integrableOn_exp_mul_complex_Ioi hz 0)
  rw [integral_exp_mul_complex_Ioi hz] at h
  simp only [RCLike.re_to_complex,Complex.exp_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,zero_add,Complex.ofReal_zero,Complex.exp_zero,
    neg_div,one_div,Complex.neg_re,Complex.inv_re,Complex.normSq_apply,z] at h
  simpa only [decay,neg_mul_neg,neg_div,neg_neg,← sq,neg_sq,add_comm] using h

variable {μ : Measure ℝ}

theorem reading_zero (μ : Measure ℝ) : reading μ 0 = μ.real univ := by
  simp [reading,kernel]

theorem cosine_zero (μ : Measure ℝ) : cosine μ 0 = μ.real univ := by
  simp [cosine]

variable [IsFiniteMeasure μ]

theorem kernel_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (m : ℕ) :
    Integrable (kernel m) μ :=
  (integrable_const (1:ℝ)).mono' (kernel_continuous m).aestronglyMeasurable
    (ae_of_all _ fun E => by rw [Real.norm_of_nonneg (kernel_bounds _ _).1];exact (kernel_bounds _ _).2)

theorem cosine_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    Integrable (fun E => Real.cos (E*t)) μ :=
  (integrable_const (1:ℝ)).mono' (by fun_prop) (ae_of_all _ fun _ => Real.abs_cos_le_one _)

theorem cosine_bound (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) : |cosine μ t| ≤ μ.real univ := by
  have h := norm_integral_le_of_norm_le (integrable_const (μ := μ) (1:ℝ))
    (f := fun E => Real.cos (E*t)) (ae_of_all _ fun _ => Real.abs_cos_le_one _)
  simpa only [cosine,Real.norm_eq_abs,integral_const,smul_eq_mul,mul_one] using h

theorem cosine_trace (μ : Measure ℝ) [IsFiniteMeasure μ] : Trace (cosine μ) := by
  refine ⟨?_,fun t => by simp [cosine],_,cosine_bound μ⟩
  exact continuous_of_dominated (F := fun t E => Real.cos (E*t))
    (fun _ => by fun_prop) (fun _ => ae_of_all _ fun _ => Real.abs_cos_le_one _)
    (integrable_const (1:ℝ)) (ae_of_all _ fun _ => by fun_prop)

theorem cosine_laplace {r : ℝ} (hr : 0 < r) :
    laplaceSample (cosine μ) r = ∫ E, r / (E^2+r^2) ∂μ := by
  let F (t E : ℝ) := decay r t * Real.cos (E*t)
  have hi : Integrable (Function.uncurry F) ((volume.restrict (Ioi (0:ℝ))).prod μ) := by
    refine ((Integrable.mul_prod (decay_integrable hr 0) (integrable_const (1:ℝ)))).mono'
      (by unfold Function.uncurry F decay;fun_prop) (ae_of_all _ fun z => ?_)
    simp only [Function.uncurry,F,norm_mul,Real.norm_of_nonneg (decay_pos _ _).le,mul_one]
    exact mul_le_of_le_one_right (decay_pos _ _).le (Real.abs_cos_le_one _)
  have h := integral_integral_swap hi
  simp only [F,integral_const_mul,laplace_cosine hr] at h
  exact h

theorem reading_eq (μ : Measure ℝ) [IsFiniteMeasure μ] (m : ℕ) :
    reading μ m = harmonic (cosine μ) m := by
  by_cases hm : m = 0
  · rw [hm,reading_zero,harmonic_zero,cosine_zero]
  have hp : 0 < (m:ℝ) := by positivity
  have hi : Integrable (fun E : ℝ => (m:ℝ)/(E^2+(m:ℝ)^2)) μ := by
    refine (integrable_const ((m:ℝ)⁻¹)).mono' (Continuous.aestronglyMeasurable ?_) (ae_of_all _ fun E => ?_)
    · exact continuous_const.div ((continuous_id.pow 2).add continuous_const) (fun _ => by positivity)
    rw [Real.norm_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
    field_simp
    nlinarith [sq_nonneg E]
  rw [harmonic,ite_eq_right hm,cosine_laplace hp,← integral_const_mul,cosine_zero,
    show μ.real univ = ∫ _ : ℝ, (1:ℝ) ∂μ by simp,
    ← integral_sub (integrable_const _) (hi.const_mul _)]
  apply integral_congr_ae
  refine ae_of_all _ fun E => ?_
  simp only [kernel,ite_eq_right hm]
  field_simp
  ring

theorem reading_tail (μ : Measure ℝ) [IsFiniteMeasure μ] (m : ℕ) :
    μ.real {E | (m:ℝ) ≤ |E|} ≤ 2 * reading μ m := by
  let S := {E : ℝ | (m:ℝ) ≤ |E|}
  have hs : MeasurableSet S := measurableSet_le measurable_const (continuous_id.abs.measurable)
  rw [reading, ← integral_const_mul,
    show μ.real {E | (m:ℝ) ≤ |E|} = ∫ E, S.indicator (fun _ => (1:ℝ)) E ∂μ by
      rw [integral_indicator_const _ hs,smul_eq_mul,mul_one]]
  refine integral_mono ((integrable_const (1:ℝ)).indicator hs)
    ((kernel_integrable μ m).const_mul _) (fun E => ?_)
  by_cases hE : E ∈ S
  · rw [indicator_of_mem hE]
    exact kernel_tail hE
  · rw [indicator_of_notMem hE]
    exact mul_nonneg zero_le_two (kernel_bounds _ _).1

theorem cosine_oscillation (μ : Measure ℝ) [IsFiniteMeasure μ] (m : ℕ) (s t : ℝ) :
    |cosine μ s - cosine μ t| ≤ μ.real univ * (m * |s-t|) + 4 * reading μ m := by
  rw [cosine,cosine,← integral_sub (cosine_integrable _ _) (cosine_integrable _ _),← Real.norm_eq_abs]
  have hi := (kernel_integrable μ m).const_mul 4
  refine (norm_integral_le_of_norm_le ((integrable_const (μ := μ) (m * |s-t|)).add hi)
    (ae_of_all _ fun E => ?_)).trans_eq ?_
  · simp only [Pi.add_apply,Real.norm_eq_abs]
    rcases le_total (m:ℝ) |E| with hE|hE
    · have h := kernel_tail hE
      have h₁ := (abs_sub _ _).trans (add_le_add (Real.abs_cos_le_one (E*s)) (Real.abs_cos_le_one (E*t)))
      linarith [mul_nonneg (Nat.cast_nonneg m) (abs_nonneg (s-t))]
    · refine (Real.abs_cos_sub_cos_le _ _).trans ?_
      rw [← mul_sub,abs_mul]
      exact (mul_le_mul_of_nonneg_right hE (abs_nonneg _)).trans
        (le_add_of_nonneg_right (mul_nonneg (by norm_num) (kernel_bounds _ _).1))
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) hi,integral_const,smul_eq_mul,integral_const_mul,reading]

end Quench.Thermal
end
