module

public import Quench.Response.Sharp

/-!
# Laboratory correlations

For a finite spectrum the windowed probe can be computed in either order.
One can first form the correlations and integrate the response in spacetime,
or Fourier transform the window and time interval before integrating against
the spectrum. All integrals in this equivalence are absolutely convergent.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Complex
open scoped ContDiff ComplexConjugate

namespace Quench

def labWave (q : Lab) (X T : ℝ) := wave q.1 X * wave (-q.2) T

def labCurrent (q : Lab) (X T : ℝ) := I * (labWave q X T - conj (labWave q X T))

def labCorrelation (ν : Measure Lab) (X T : ℝ) := ∫ q, labWave q X T ∂ν

def labResponse (ν : Measure Lab) (X T : ℝ) := ∫ q, labCurrent q X T ∂ν

theorem norm_labWave (q : Lab) (X T : ℝ) : ‖labWave q X T‖ = 1 := by
  simp [labWave, norm_wave]

theorem norm_labCurrent (q : Lab) (X T : ℝ) : ‖labCurrent q X T‖ ≤ 2 := by
  rw [labCurrent, norm_mul, norm_I, one_mul]
  exact (norm_sub_le _ _).trans (by simp [norm_labWave, one_add_one_eq_two])

theorem conj_wave (u t : ℝ) : conj (wave u t) = wave (-u) t := by
  rw [wave, wave, ← Complex.exp_conj, map_mul, conj_ofReal, conj_I, neg_mul,
    ofReal_neg, neg_mul, mul_neg]

theorem wave_sub (u v t : ℝ) : wave (u-v) t = wave (-v) t * wave u t := by
  simp only [wave, ← Complex.exp_add, ofReal_mul, ofReal_neg, ofReal_sub]
  congr 1
  ring

variable {χ : ℝ → ℝ} {ν : Measure Lab}

theorem labWave_integrable [IsFiniteMeasure ν] (X T : ℝ) :
    Integrable (fun q => labWave q X T) ν := by
  have hc : Continuous (fun q => labWave q X T) := by unfold labWave wave; fun_prop
  exact (integrable_const (1:ℝ)).mono' hc.aestronglyMeasurable
    (ae_of_all _ fun q => (norm_labWave q X T).le)

theorem labResponse_eq [IsFiniteMeasure ν] (X T : ℝ) :
    labResponse ν X T = I * (labCorrelation ν X T - conj (labCorrelation ν X T)) := by
  have hi := labWave_integrable (ν := ν) X T
  have hj : Integrable (fun q => conj (labWave q X T)) ν := by
    have hc : Continuous (fun q => conj (labWave q X T)) := by unfold labWave wave; fun_prop
    exact (integrable_const (1:ℝ)).mono' hc.aestronglyMeasurable
      (ae_of_all _ fun q => by simp [norm_labWave])
  rw [labResponse, labCorrelation]
  simp only [labCurrent, integral_const_mul, integral_sub hi hj, integral_conj]

/-- Interchanging a signed time interval with a finite spectral integral. -/
theorem interval_spectral_swap [IsFiniteMeasure ν] {F : Lab → ℝ → ℂ}
    (hc : Continuous (Function.uncurry F)) {C : ℝ} (hb : ∀ q t, ‖F q t‖ ≤ C) (s : ℝ) :
    (∫ q, (∫ t in (0:ℝ)..s, F q t) ∂ν) = ∫ t in (0:ℝ)..s, ∫ q, F q t ∂ν := by
  have he (a b : ℝ) : (∫ q, ∫ t in Ioc a b, F q t ∂volume ∂ν) =
      ∫ t in Ioc a b, ∫ q, F q t ∂ν := by
    refine integral_integral_swap ?_
    exact (integrable_const C).mono' hc.aestronglyMeasurable (ae_of_all _ fun p => hb _ _)
  rcases le_total 0 s with hs | hs
  · simp only [intervalIntegral.integral_of_le hs, he]
  · simp only [intervalIntegral.integral_of_ge hs, integral_neg, he]

def endpointRate (χ : ℝ → ℝ) (κ : ℝ) (q : Lab) (T : ℝ) :=
  I * (packet χ (q.1-κ) * wave (-q.2) T - packet χ (-q.1-κ) * wave q.2 T)

theorem endpointRate_integral (χ : ℝ → ℝ) (κ s : ℝ) (q : Lab) :
    (∫ T in (0:ℝ)..s, endpointRate χ κ q T) = endpointProbe χ (κ,s) q := by
  have hi (a : ℂ) (u : ℝ) : IntervalIntegrable (fun t => a * wave u t) volume 0 s :=
    ((wave_continuous u).intervalIntegrable _ _).const_mul a
  simp only [endpointRate, endpointProbe, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hi _ _) (hi _ _), sharp]

theorem endpointRate_eq (hi : Integrable χ volume) (κ T : ℝ) (q : Lab) :
    endpointRate χ κ q T = ∫ X : ℝ, wave (-κ) X * (χ X : ℂ) * labCurrent q X T := by
  have h (u : ℝ) : Integrable (fun X => wave u X * (χ X : ℂ)) volume :=
    hi.ofReal.bdd_mul (wave_continuous _).aestronglyMeasurable
      (ae_of_all _ fun X => (norm_wave u X).le)
  simp only [endpointRate, packet, ← integral_mul_const,
    ← integral_sub ((h _).mul_const _) ((h _).mul_const _), ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun X => ?_
  simp only [labCurrent, labWave, map_mul, conj_wave, neg_neg, wave_sub]
  ring

theorem endpointRate_response [IsFiniteMeasure ν] (hc : Continuous χ) (hk : HasCompactSupport χ)
    (κ T : ℝ) :
    (∫ q, endpointRate χ κ q T ∂ν) =
      ∫ X : ℝ, wave (-κ) X * (χ X : ℂ) * labResponse ν X T := by
  have hi := hc.integrable_of_hasCompactSupport (μ := volume) hk
  let F := fun q X => wave (-κ) X * (χ X : ℂ) * labCurrent q X T
  have hm : Continuous (Function.uncurry F) := by
    unfold Function.uncurry F labCurrent labWave wave
    fun_prop
  have hj : Integrable (Function.uncurry F) (ν.prod volume) := by
    refine ((integrable_const (2:ℝ)).mul_prod hi.norm).mono' hm.aestronglyMeasurable ?_
    refine ae_of_all _ fun p => ?_
    simp only [F, Function.uncurry, norm_mul, norm_wave, one_mul, norm_real]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_labCurrent _ _ _) (norm_nonneg _)
  simp only [endpointRate_eq hi, labResponse, ← integral_const_mul]
  exact integral_integral_swap hj

theorem endpoint_response [IsFiniteMeasure ν] (hc : Continuous χ) (hk : HasCompactSupport χ)
    (κ s : ℝ) :
    endpoint ν χ (κ,s) =
      ∫ T in (0:ℝ)..s, ∫ X : ℝ, wave (-κ) X * (χ X : ℂ) * labResponse ν X T := by
  have hp := packet_continuous hc hk
  have hf : Continuous (Function.uncurry (endpointRate χ κ)) := by
    unfold Function.uncurry endpointRate wave
    fun_prop
  have hb (u : ℝ) : ‖packet χ u‖ ≤ ∫ X : ℝ, ‖χ X‖ := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp only [norm_mul, norm_wave, one_mul, norm_real]
  have hb' (q : Lab) (T : ℝ) :
      ‖endpointRate χ κ q T‖ ≤ (∫ X : ℝ, ‖χ X‖) + ∫ X : ℝ, ‖χ X‖ := by
    rw [endpointRate, norm_mul, norm_I, one_mul]
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_mul, norm_wave, mul_one]
    exact add_le_add (hb _) (hb _)
  simpa only [endpointRate_integral, endpointRate_response hc hk, endpoint] using
    interval_spectral_swap (ν := ν) hf hb' s

end Quench
end
