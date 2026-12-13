module

public import Quench.Response.ClockFilter

/-!
# Locality of the filtered correlation

Each sinc factor averages a time translate over a symmetric interval.
After three such averages the two opposite translations used to obtain
the sine factor still involve only times up to 1/M. Hence an exponential
commutator bound controls every Fourier coefficient sufficiently far
outside that interval's propagation cone.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory Topology Complex
open scoped ComplexConjugate

namespace Quench

theorem wave_unit_difference (u : ℝ) :
    wave u 1 - wave u (-1) = 2 * (Real.sin u:ℂ) * I := by
  simp only [wave,mul_one,mul_neg,ofReal_neg,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,
    ofReal_sin]
  ring

theorem wave_interval (u : ℝ) :
    (∫ t in (-1:ℝ)..1, wave u t) = 2 * (Real.sinc u:ℂ) := by
  by_cases hu : u = 0
  · simp [hu,wave,intervalIntegral.integral_const,real_smul]; norm_num
  have he : (u:ℂ) * I * (∫ t in (-1:ℝ)..1, wave u t) = wave u 1 - wave u (-1) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => wave_deriv u t)
      ((continuous_const.mul (wave_continuous u)).intervalIntegrable _ _)
  apply mul_left_cancel₀ (show (u:ℂ) * I ≠ 0 from
    mul_ne_zero (ofReal_ne_zero.mpr hu) I_ne_zero)
  rw [he,wave_unit_difference,← mul_sinc,ofReal_mul]
  ring

theorem labWave_shift (q : Lab) (X T r t : ℝ) :
    labWave q X (T+r*t) = labWave q X T * wave (-(q.2*r)) t := by
  rw [labWave,labWave,wave_add,mul_assoc]
  simp only [wave,neg_mul,mul_assoc]

theorem labCurrent_average (q : Lab) (X T r : ℝ) :
    (∫ t in (-1:ℝ)..1, labCurrent q X (T+r*t)) =
      2 * labCurrent q X T * (Real.sinc (q.2*r):ℂ) := by
  have hi (a : ℂ) (u : ℝ) : IntervalIntegrable (fun t => a * wave u t) volume (-1) 1 :=
    ((wave_continuous u).intervalIntegrable _ _).const_mul a
  simp only [labCurrent,labWave_shift,map_mul,conj_wave,neg_neg,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hi _ _) (hi _ _),wave_interval,Real.sinc_neg]
  ring

def averagedProbe (X r : ℝ) (m : ℕ) (T : ℝ) (q : Lab) :=
  labCurrent q X T * (Real.sinc (q.2*r):ℂ)^m

def averagedResponse (ν : Measure Lab) (X r : ℝ) (m : ℕ) (T : ℝ) :=
  ∫ q, averagedProbe X r m T q ∂ν

theorem averagedProbe_bound (X r : ℝ) (m : ℕ) (T : ℝ) (q : Lab) :
    ‖averagedProbe X r m T q‖ ≤ 2 := by
  rw [averagedProbe,norm_mul,norm_pow,norm_real]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (Real.abs_sinc_le_one _))).trans (norm_labCurrent _ _ _)

variable {ν : Measure Lab} [IsFiniteMeasure ν]

theorem averagedProbe_integrable (X r : ℝ) (m : ℕ) (T : ℝ) :
    Integrable (averagedProbe X r m T) ν := by
  have hc : Continuous (averagedProbe X r m T) := by
    have h := Real.continuous_sinc
    unfold averagedProbe labCurrent labWave wave
    fun_prop
  exact (integrable_const (2:ℝ)).mono' hc.aestronglyMeasurable
    (ae_of_all _ fun _ => averagedProbe_bound _ _ _ _ _)

theorem averagedResponse_succ (X r : ℝ) (m : ℕ) (T : ℝ) :
    (∫ t in (-1:ℝ)..1, averagedResponse ν X r m (T+r*t)) =
      2 * averagedResponse ν X r (m+1) T := by
  let F := fun t q => averagedProbe X r m (T+r*t) q
  have hc : Continuous (Function.uncurry F) := by
    have h := Real.continuous_sinc
    unfold F Function.uncurry averagedProbe labCurrent labWave wave
    fun_prop
  have hi : Integrable (Function.uncurry F) ((volume.restrict (Ioc (-1) 1)).prod ν) :=
    (integrable_const (2:ℝ)).mono' hc.aestronglyMeasurable
      (ae_of_all _ fun _ => averagedProbe_bound _ _ _ _ _)
  have he (q : Lab) : (∫ t in Ioc (-1) 1, F t q) = 2 * averagedProbe X r (m+1) T q := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    simp only [F,averagedProbe,intervalIntegral.integral_mul_const,labCurrent_average,pow_succ]
    ring
  rw [averagedResponse, ← integral_const_mul, intervalIntegral.integral_of_le (by norm_num)]
  exact (integral_integral_swap hi).trans (integral_congr_ae (ae_of_all _ he))

theorem averagedResponse_bound {X r T C : ℝ} (m : ℕ)
    (h : ∀ t : ℝ, |t| ≤ |T| + m * |r| → ‖labResponse ν X t‖ ≤ C) :
    ‖averagedResponse ν X r m T‖ ≤ C := by
  induction m generalizing T with
  | zero =>
    simpa [averagedResponse,averagedProbe,labResponse] using h T (by simp)
  | succ m ih =>
    have hb (t : ℝ) (ht : t ∈ uIoc (-1) 1) : ‖averagedResponse ν X r m (T+r*t)‖ ≤ C := by
      apply ih
      intro u hu
      apply h
      have ht' : |t| ≤ 1 := by
        rw [uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at ht
        exact abs_le.mpr ⟨ht.1.le,ht.2⟩
      have he := abs_add_le T (r*t)
      rw [abs_mul] at he
      push_cast
      linarith [mul_le_of_le_one_right (abs_nonneg r) ht']
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [averagedResponse_succ,norm_mul,norm_ofNat] at hi
    norm_num at hi
    linarith

theorem labCurrent_difference (q : Lab) (X r : ℝ) :
    labCurrent q X r - labCurrent q X (-r) =
      2 * (Real.sin (q.2*r):ℂ) * (wave q.1 X + wave (-q.1) X) := by
  have he : wave q.2 r - wave (-q.2) r = 2 * (Real.sin (q.2*r):ℂ) * I := by
    simpa only [wave,mul_one,mul_neg,neg_mul] using wave_unit_difference (q.2*r)
  have hj : 2 * (Real.sin (q.2*r):ℂ) = -I * (wave q.2 r - wave (-q.2) r) := by
    rw [he,neg_mul,mul_left_comm I,I_mul_I]
    ring
  rw [hj]
  have hneg (E : ℝ) : wave E (-r) = wave (-E) r := by simp [wave]
  simp only [labCurrent,labWave,hneg,map_mul,conj_wave,neg_neg]
  ring

theorem clock_coefficient (hv : Passive ν) {M : ℝ} (hM : 0 < M) (n : ℝ) (j : ℤ) :
    2 * spatialCoefficient (filtered ν (clockFilter M)) n j =
      averagedResponse ν (j/n) (clockRadius M) 3 (clockRadius M) -
      averagedResponse ν (j/n) (clockRadius M) 3 (-clockRadius M) := by
  rw [(clockFilter_odd hM).coefficient hv, ← integral_const_mul,averagedResponse,averagedResponse,
    ← integral_sub (averagedProbe_integrable _ _ _ _) (averagedProbe_integrable _ _ _ _)]
  apply integral_congr_ae
  refine ae_of_all _ fun q => ?_
  simp only [averagedProbe, ← sub_mul,labCurrent_difference,clockFilter,ofReal_mul,ofReal_pow]
  ring

theorem clock_coefficient_bound (hv : Passive ν) {M C : ℝ} (hM : 0 < M) (n : ℝ) (j : ℤ)
    (hh : ∀ t, |t| ≤ 1/M → ‖labResponse ν (j/n) t‖ ≤ C) :
    ‖spatialCoefficient (filtered ν (clockFilter M)) n j‖ ≤ C := by
  have hp : 0 < clockRadius M := by unfold clockRadius; positivity
  have he : |clockRadius M| + (3 : ℕ) * |clockRadius M| = 1/M := by
    rw [abs_of_pos hp,clockRadius]
    push_cast
    field_simp
    ring
  have hi := norm_sub_le (averagedResponse ν (j/n) (clockRadius M) 3 (clockRadius M))
    (averagedResponse ν (j/n) (clockRadius M) 3 (-clockRadius M))
  rw [← clock_coefficient hv hM,norm_mul,norm_ofNat] at hi
  have h₁ := averagedResponse_bound (ν := ν) (X := j/n) (T := clockRadius M)
    (r := clockRadius M) 3 (C := C) (fun t ht => hh _ (ht.trans_eq he))
  have h₂ := averagedResponse_bound (ν := ν) (X := j/n) (T := -clockRadius M)
    (r := clockRadius M) 3 (C := C) (fun t ht => hh _ (by rwa [abs_neg,he] at ht))
  linarith

end Quench
end
