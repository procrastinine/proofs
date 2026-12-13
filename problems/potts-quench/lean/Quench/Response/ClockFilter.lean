module

public import Quench.Response.OddFilter
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# A compact time test for a frequency band

Three averages over a symmetric time interval give a cube of the sinc
function in frequency. Taking the odd difference of two translates
adds a sine factor. The resulting filter has the sign of the frequency
and is bounded below in the band to be measured.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Quench

def clockRadius (M : ℝ) := (4*M)⁻¹

def clockFilter (M E : ℝ) := Real.sin (E*clockRadius M) * Real.sinc (E*clockRadius M)^3

theorem mul_sinc (x : ℝ) : x * Real.sinc x = Real.sin x := by
  by_cases h : x = 0
  · simp [h]
  rw [Real.sinc_of_ne_zero h]
  field_simp

theorem clockFilter_continuous (M : ℝ) : Continuous (clockFilter M) :=
  (Real.continuous_sin.comp (continuous_id.mul continuous_const)).mul
    ((Real.continuous_sinc.comp (continuous_id.mul continuous_const)).pow 3)

theorem clockFilter_pow (M E : ℝ) :
    clockFilter M E = (E*clockRadius M) * Real.sinc (E*clockRadius M)^4 := by
  rw [clockFilter,← mul_sinc]
  ring

theorem clockFilter_norm (M E : ℝ) : |clockFilter M E| ≤ 1 := by
  rw [clockFilter,abs_mul,abs_pow]
  exact (mul_le_of_le_one_left (by positivity) (Real.abs_sin_le_one _)).trans
    (pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one _))

theorem clockFilter_decay (M E : ℝ) : |clockFilter M E| ≤ 25 * softWeight (E/M) := by
  let y := E*clockRadius M
  have hs := Real.abs_sinc_le_one y
  have h₁ : |y| * |Real.sinc y| ≤ 1 := by
    rw [← abs_mul,mul_sinc]
    exact Real.abs_sin_le_one _
  have h₂ : (1+|E/M|) * |Real.sinc y| ≤ 5 := by
    rw [show E/M = 4*y by unfold y clockRadius; rw [mul_inv]; ring,abs_mul,abs_of_pos
      (by norm_num : (0:ℝ)<4)]
    linarith
  have h₃ := pow_le_pow_left₀ (by positivity) h₂ 2
  rw [mul_pow] at h₃
  have h₄ : |clockFilter M E| ≤ |Real.sinc y|^2 := by
    change |Real.sin y * Real.sinc y^3| ≤ _
    rw [abs_mul,abs_pow,pow_succ',← mul_assoc]
    exact mul_le_of_le_one_left (by positivity)
      ((mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans hs)
  rw [softWeight,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  exact (mul_le_mul_of_nonneg_left h₄ (sq_nonneg _)).trans (by rw [sq_abs]; norm_num at h₃; exact h₃)

variable {M E : ℝ} {ν : Measure Lab}

theorem clockFilter_lower (hM : 0 < M) (he : M ≤ E) (he' : E ≤ 2*M) :
    (1:ℝ)/64 ≤ clockFilter M E := by
  let y := E * clockRadius M
  have hl : 1/4 ≤ y := by
    unfold y clockRadius
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    linarith
  have hu : y ≤ 1/2 := by
    unfold y clockRadius
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    linarith
  have hs : 1/2 ≤ Real.sinc y := by
    refine le_trans ?_ (Real.cos_le_sinc (by
      rw [abs_of_nonneg (by linarith : 0 ≤ y)]
      linarith [Real.two_le_pi]))
    exact le_trans (by nlinarith : 1/2 ≤ 1 - y^2/2) Real.one_sub_sq_div_two_le_cos
  rw [clockFilter_pow]
  exact le_trans (by norm_num : (1:ℝ)/64 ≤ 1/4 * (1/2)^4)
    (mul_le_mul hl (pow_le_pow_left₀ (by norm_num) hs _) (by norm_num) (by linarith : 0 ≤ y))

theorem clockFilter_odd [IsFiniteMeasure ν] (hM : 0 < M) : OddFilter ν (clockFilter M) := by
  refine ⟨(clockFilter_continuous _).measurable,fun E => ?_,fun E hE => ?_,?_⟩
  · simp [clockFilter,neg_mul,Real.sinc_neg]
  · rw [clockFilter_pow]
    unfold clockRadius
    positivity
  · exact (integrable_const (1:ℝ)).mono'
      ((clockFilter_continuous M).comp continuous_snd).aestronglyMeasurable
      (ae_of_all _ fun _ => clockFilter_norm _ _)

def clockConstant (D b : ℝ) := 50 * (D + D*2^b*(1-2^(b-2))⁻¹)

theorem clockConstant_nonneg {D b : ℝ} (hD : 0 ≤ D) (hb : b < 2) :
    0 ≤ clockConstant D b := by
  have hd := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg
    (by norm_num : (1:ℝ) < 2) (sub_neg.mpr hb))
  unfold clockConstant
  positivity

theorem MarginalGrowth.clock_mass {νs : ℕ → Measure Lab} [∀ i, IsFiniteMeasure (νs i)]
    {D b : ℝ} (hg : MarginalGrowth νs Prod.snd D b) (hD : 0 ≤ D) (hb : b < 2)
    (i : ℕ) (hM : 1 ≤ M) :
    2 * (∫ q, clockFilter M q.2 ∂νs i) ≤ clockConstant D b * M^b := by
  have hp := zero_lt_one.trans_le hM
  let e := fun q : Lab => q.2/M
  have hc : Continuous e := by unfold e; fun_prop
  have hg' : MarginalGrowth νs e (D*M^b) b := by
    intro j P hP
    have hi := hg j (M*P) (one_le_mul_of_one_le_of_one_le hM hP)
    rw [Real.mul_rpow hp.le (by linarith : 0 ≤ P),← mul_assoc] at hi
    exact (measure_mono (show {q | |e q| ≤ P} ⊆ {q : Lab | |q.2| ≤ M*P} from by
      intro q hq
      change |q.2/M| ≤ P at hq
      rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm P] at hq
      exact hq)).trans hi
  have h := hg'.mass hc (by positivity) hb i
  have hi : Integrable (softWeight ∘ e) (νs i) :=
    (integrable_const (1:ℝ)).mono' (softWeight_continuous.comp hc).aestronglyMeasurable
      (ae_of_all _ fun q => by
        rw [Function.comp_apply,Real.norm_of_nonneg (softWeight_pos _).le]
        exact softWeight_le_one _)
  have hd := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg
    (by norm_num : (1:ℝ) < 2) (sub_neg.mpr hb))
  rw [weighted,withDensity_apply _ .univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (softWeight_pos _).le),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  have he := integral_mono (clockFilter_odd hp).integrable (hi.const_mul 25)
    (fun q => (le_abs_self _).trans (clockFilter_decay M q.2))
  rw [integral_const_mul] at he
  unfold clockConstant
  linarith

end Quench
end
