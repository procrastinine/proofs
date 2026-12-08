import Kpz.Transport.ScalarSupport

/-! # The resolvent comparison for the scalar model -/

noncomputable section
open Real MeasureTheory Set
namespace Kpz.Transport.Scalar

def response (μ : Measure ℝ) (v : ℝ) := ∫ w : ℝ, v^2/(v^2+w^2) ∂μ

private lemma response_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] {v : ℝ} (hv : 0 < v) :
    Integrable (fun w : ℝ => v^2/(v^2+w^2)) μ := by
  apply (integrable_const (1:ℝ)).mono' ((by fun_prop : Measurable (fun w : ℝ => v^2/(v^2+w^2))).aestronglyMeasurable)
  exact ae_of_all _ fun w => by
    rw [Real.norm_of_nonneg (by positivity)]
    exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (sq_nonneg _))

theorem resolvent_compare {x y : ℝ} (h : Parameters x y) {v : ℝ} (hv : 0 < v) :
    response zeroCurrent (sqrt ((v^2+32*(x^6)^2)/2)) / (1+32*(x^6)^2/v^2) ≤ response (I x y) v := by
  let D := x^6
  let u := sqrt ((v^2+32*D^2)/2)
  have hu : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have hu2 : u^2 = (v^2+32*D^2)/2 := Real.sq_sqrt (by positivity)
  have hv2 : 0 < v^2 := sq_pos_of_pos hv
  have hc : 0 < 1+32*D^2/v^2 := by positivity
  have : IsFiniteMeasure (core x y) := ⟨by rw [core_univ h]; finiteness⟩
  have : IsFiniteMeasure (zeroCore x) := ⟨by rw [zeroCore_univ h.x_pos]; finiteness⟩
  have : IsFiniteMeasure (I x y) := ⟨by rw [I_univ h]; norm_num⟩
  have : IsFiniteMeasure (outer x) := isFiniteMeasure_of_le (I x y) (by rw [I_decomp]; exact Measure.le_add_left le_rfl)
  let f := fun w : ℝ => v^2/(v^2+w^2)
  let g := fun w : ℝ => u^2/(u^2+w^2)/(1+32*D^2/v^2)
  have hg (w : ℝ) : g w = v^2/(v^2+2*w^2+32*D^2) := by dsimp [g]; rw [hu2]; field_simp; ring
  have hgu (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable g μ := (response_integrable μ hu).div_const _
  have hfg (w : ℝ) : g w ≤ f w := by
    rw [hg]; apply div_le_div_of_nonneg_left hv2.le (by positivity)
    nlinarith [sq_nonneg w,sq_nonneg D]
  have hcore : (∫ w, g w ∂zeroCore x) ≤ ∫ w, f w ∂core x y := by
    let M := v^2/(v^2+D^2)
    have hg' (w : ℝ) : g w ≤ M := by
      rw [hg]; apply div_le_div_of_nonneg_left hv2.le (by positivity)
      nlinarith [sq_nonneg w,sq_nonneg D]
    have hM : (∫ _ : ℝ, M ∂zeroCore x) = ∫ _ : ℝ, M ∂core x y := by
      simp only [integral_const,measureReal_def,core_univ h,zeroCore_univ h.x_pos]
    calc _ ≤ ∫ _ : ℝ, M ∂zeroCore x := integral_mono (hgu _) (integrable_const _) hg'
         _ = ∫ _ : ℝ, M ∂core x y := hM
         _ ≤ _ := by
           apply integral_mono_ae (integrable_const _) (response_integrable _ hv)
           have H : ∀ᵐ w ∂core x y, w ∈ Icc (-D) D := ae_iff.mpr (core_supported h)
           filter_upwards [H] with w hw
           exact div_le_div_of_nonneg_left hv2.le (by positivity) (add_le_add_right (sq_le_sq' hw.1 hw.2) _)
  change (∫ w, u^2/(u^2+w^2) ∂zeroCurrent)/(1+32*D^2/v^2) ≤ ∫ w, f w ∂I x y
  rw [← integral_div]
  change (∫ w, g w ∂zeroCurrent) ≤ ∫ w, f w ∂I x y
  rw [zero_decomp h.x_pos.le h.x_le,I_decomp,integral_add_measure (hgu _) (hgu _),
    integral_add_measure (response_integrable _ hv) (response_integrable _ hv)]
  exact add_le_add hcore (integral_mono (hgu _) (response_integrable _ hv) hfg)

lemma response_zero_half {v : ℝ} (hv : 0 < v) :
    response zeroCurrent (sqrt (v^2/2)) ≤ response zeroCurrent v := by
  have : IsFiniteMeasure zeroCurrent := ⟨by rw [zeroCurrent_univ]; norm_num⟩
  apply integral_mono (response_integrable _ (sqrt_pos.mpr (by positivity))) (response_integrable _ hv)
  intro w
  rw [sq_sqrt (show 0 ≤ v^2/2 by positivity)]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_nonneg (sq_nonneg v) (sq_nonneg w)]

theorem response_comparison_at {k v : ℝ} (hv : 0 < v) (hp : k ≠ 0 → Parameters (xAt k) (yAt k))
    (hd : k ≠ 0 → 0 < Dk k) :
    response zeroCurrent (sqrt ((v^2+32*(Dk k)^2)/2)) / (1+32*(Dk k)^2/v^2) ≤ response (currentAt k) v := by
  rcases eq_or_ne k 0 with rfl | hk
  · simpa [Dk,currentAt_zero] using response_zero_half hv
  · rw [currentAt,if_neg hk,← xAt_six (hd hk)]
    exact resolvent_compare (hp hk) hv

end Kpz.Transport.Scalar
