module

public import Kpz.Profile.WaveMomentumTest

/-!
# The spatial weights of the exponential momentum packet

Testing the cosine transform after translating the packet by s weights
the original correlations by the average of two Cauchy kernels centered
at s and −s. In particular the test can be expressed directly in space.
-/

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory
open scoped Topology ENNReal

namespace Kpz.Profile.UniformColour.Certificate.Clock

/-- Symmetric Cauchy test of a spatial displacement x. -/
def cauchyWeight (s x : ℝ) : ℝ :=
  ((1 + (x-s)^2)⁻¹ + (1 + (x+s)^2)⁻¹) / 2

lemma cauchyWeight_bound (s x : ℝ) : |cauchyWeight s x| ≤ 1 := by
  have h (y : ℝ) : (1 + y^2)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg y])
  rw [cauchyWeight, abs_of_nonneg (by positivity)]
  linarith [h (x-s), h (x+s)]

private lemma packet_half (x : ℝ) :
    (∫ k in Ioi (0:ℝ), (packetDensity k : ℂ) * phase (x*k)) =
      (-1 / (-1 + Complex.I*x)) / 2 := by
  have h : (-1 + Complex.I*(x:ℂ)).re < 0 := by simp
  trans ∫ k in Ioi (0:ℝ), Complex.exp ((-1 + Complex.I*x) * (k:ℂ)) / 2
  · refine setIntegral_congr_fun measurableSet_Ioi (fun k hk => ?_)
    simp only [phase, packetDensity, abs_of_pos (mem_Ioi.mp hk), Complex.ofReal_div,
      Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_mul]
    rw [div_mul_eq_mul_div, ← Complex.exp_add]
    congr 2
    ring
  · rw [integral_div, integral_exp_mul_complex_Ioi h]
    simp

private lemma packet_rat (x : ℝ) :
    (-1 / (-1 + Complex.I*x)) / 2 + (-1 / (-1 + Complex.I*(-(x:ℂ)))) / 2 =
      ((1 + (x:ℂ)^2)⁻¹) := by
  have h (y : ℝ) : -1 + Complex.I*(y:ℂ) ≠ 0 := by
    intro e
    have := congrArg Complex.re e
    simp at this
  have h₁ := h x
  have h₂ := h (-x)
  rw [Complex.ofReal_neg] at h₂
  have h₃ : 1 + (x:ℂ)^2 ≠ 0 := by
    exact_mod_cast (show (1 + x^2 : ℝ) ≠ 0 by positivity)
  rw [mul_neg, ← sub_eq_add_neg] at h₂ ⊢
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- The characteristic function of the packet measure. -/
theorem packet_phase (x : ℝ) :
    (∫ k, phase (x*k) ∂packetMeasure) = (((1 + x^2)⁻¹ : ℝ) : ℂ) := by
  have hd : Measurable (fun k => ENNReal.ofReal (packetDensity k)) := by
    unfold packetDensity
    fun_prop
  have h : Integrable (fun k => phase (x*k)) packetMeasure :=
    (integrable_const (1:ℝ)).mono' (by unfold phase; fun_prop)
      (.of_forall fun _ => (Complex.norm_exp_I_mul_ofReal _).le)
  rw [packetMeasure, integrable_withDensity_iff_integrable_smul' hd (by simp)] at h
  rw [packetMeasure, integral_withDensity_eq_integral_toReal_smul hd (by simp),
    ← integral_add_compl measurableSet_Ioi h, compl_Ioi]
  simp only [ENNReal.toReal_ofReal (packetDensity_pos _).le, Complex.real_smul]
  have he := integral_comp_neg_Ioi 0 (fun k => (packetDensity k : ℂ) * phase (x*k))
  rw [neg_zero] at he
  rw [← he, packet_half]
  have hep (k : ℝ) : (packetDensity (-k):ℂ) * phase (x*(-k)) =
      (packetDensity k:ℂ) * phase ((-x)*k) := by simp [packetDensity, neg_mul]
  simp_rw [hep, packet_half]
  push_cast
  exact packet_rat x

private lemma test_as_phases (s a k : ℝ) :
    phase (s*(-k)) * (cos (k*a) : ℂ) =
      (phase ((a-s)*k) + phase ((-(a+s))*k)) / 2 := by
  have he : (cos (k*a) : ℂ) = (phase (k*a) + phase (-(k*a))) / 2 := by
    rw [Complex.ofReal_cos, phase, phase, Complex.ofReal_neg,
      mul_comm Complex.I, mul_comm Complex.I, ← Complex.cos_add_sin_I,
      ← Complex.cos_add_sin_I, Complex.cos_neg, Complex.sin_neg]
    ring
  rw [he, ← mul_div_assoc, mul_add]
  simp only [phase, ← Complex.exp_add]
  congr 3 <;> push_cast <;> ring

lemma packet_cosine (s a : ℝ) :
    (∫ k, phase (s*(-k)) * (cos (k*a) : ℂ) ∂packetMeasure) = (cauchyWeight s a : ℂ) := by
  have hi (x : ℝ) : Integrable (fun k => phase (x*k)) packetMeasure :=
    (integrable_const (1:ℝ)).mono' (by unfold phase; fun_prop)
      (.of_forall fun _ => (Complex.norm_exp_I_mul_ofReal _).le)
  simp_rw [test_as_phases]
  rw [integral_div, integral_add (hi _) (hi _), packet_phase, packet_phase, neg_sq, cauchyWeight]
  push_cast
  rfl

/-- Exact real-space formula for the translated packet test of any summable
correlation sequence. The time and the momentum scale are independent. -/
theorem packet_cosine_series {c : ℤ → ℝ} (hc : Summable c) (N s : ℝ) :
    (∫ k, phase (s*(-k)) * ((∑' x : ℤ, cos (k/N^2*x) * c x : ℝ) : ℂ) ∂packetMeasure) =
      ∑' x : ℤ, (cauchyWeight s (x/N^2) : ℂ) * (c x : ℂ) := by
  let F (x : ℤ) (k : ℝ) := phase (s*(-k)) * (cos (k/N^2*x) : ℂ) * (c x : ℂ)
  have hb (x : ℤ) (k : ℝ) : ‖F x k‖ ≤ ‖c x‖ := by
    simp only [F, phase, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_real]
    exact mul_le_of_le_one_left (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)
  have hi (x : ℤ) : Integrable (F x) packetMeasure :=
    (integrable_const ‖c x‖).mono' (by unfold F phase; fun_prop) (.of_forall (hb x))
  have hsum : Summable fun x => ∫ k, ‖F x k‖ ∂packetMeasure := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun x => ?_) hc.norm
    simpa using integral_mono (hi x).norm (integrable_const ‖c x‖) (hb x)
  have h : (fun k => phase (s*(-k)) * ((∑' x : ℤ, cos (k/N^2*x) * c x : ℝ) : ℂ)) =
      fun k => ∑' x : ℤ, F x k := by
    funext k
    rw [Complex.ofReal_tsum, ← tsum_mul_left]
    exact tsum_congr fun x => by rw [Complex.ofReal_mul, ← mul_assoc]
  rw [h, ← integral_tsum_of_summable_integral_norm hi hsum]
  refine tsum_congr fun x => ?_
  unfold F
  rw [integral_mul_const, ← packet_cosine]
  congr 1
  apply integral_congr_ae
  filter_upwards with k
  rw [show k/N^2*x = k*((x:ℝ)/N^2) by ring]

end Kpz.Profile.UniformColour.Certificate.Clock
