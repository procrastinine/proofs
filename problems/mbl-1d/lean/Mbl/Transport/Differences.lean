module

public import Mbl.Transport.Current
public import Mbl.LateTime.SmoothWindow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Frequency multipliers for difference quotients

A squared difference quotient has a nonnegative frequency
multiplier converging pointwise to ω² and bounded by ω².
The corresponding correlation can be evaluated by four time
translations without any moment hypothesis.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology ComplexConjugate

namespace Mbl.Transport

open Mbl.LateTime

def quotientWeight (s ω : ℝ) := (s⁻¹)^2 * displacement ω s

lemma quotientWeight_nonneg (s ω : ℝ) : 0 ≤ quotientWeight s ω :=
  mul_nonneg (sq_nonneg _) (displacement_nonneg _ _)

lemma quotientWeight_eq (s ω : ℝ) :
    quotientWeight s ω = ‖s⁻¹ • (phase ω s - 1)‖^2 := by
  rw [quotientWeight, displacement, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

lemma quotientWeight_le (s ω : ℝ) : quotientWeight s ω ≤ ω^2 := by
  by_cases hs : s = 0
  · simp [hs, quotientWeight, sq_nonneg]
  have ht : ‖phase ω s - 1‖ ≤ ‖s*ω‖ := by
    rw [phase, mul_comm _ Complex.I]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  rw [quotientWeight_eq, norm_smul]
  apply le_trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ht (norm_nonneg _)) 2)
  rw [← norm_mul, inv_mul_cancel_left₀ hs, Real.norm_eq_abs, sq_abs]

lemma quotientWeight_limit (ω : ℝ) :
    Tendsto (fun s => quotientWeight s ω) (𝓝[≠] 0) (𝓝 (ω^2)) := by
  have hd : HasDerivAt (phase ω) ((ω:ℂ)*Complex.I) 0 := by
    unfold phase
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const ω).ofReal_comp.mul_const Complex.I).cexp
  simp_rw [quotientWeight_eq]
  simpa only [zero_add, show phase ω 0 = 1 by simp [phase], norm_mul, Complex.norm_real,
    Complex.norm_I, mul_one, Real.norm_eq_abs, sq_abs] using hd.tendsto_slope_zero.norm.pow 2

lemma quotientWeight_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (s : ℝ) :
    Integrable (quotientWeight s) μ :=
  (displacement_integrable μ s).const_mul _

lemma phase_time_neg (ω s : ℝ) : phase ω (-s) = conj (phase ω s) := by
  simp only [phase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    neg_mul, Complex.ofReal_neg, mul_neg]

lemma displacement_phase (ω s t : ℝ) :
    displacement ω s • phase ω t =
      (phase ω t - phase ω (t-s)) - (phase ω (t+s) - phase ω t) := by
  rw [sub_eq_add_neg t s, phase_time_add, phase_time_neg, phase_time_add, Complex.real_smul,
    displacement_eq, Complex.ofReal_sub, ← Complex.add_conj]
  push_cast
  ring

lemma quotientWeight_charFun (μ : Measure ℝ) [IsFiniteMeasure μ] (s t : ℝ) :
    (∫ ω, quotientWeight s ω • phase ω t ∂μ) =
      (s⁻¹)^2 • ((charFun μ t - charFun μ (t-s)) - (charFun μ (t+s) - charFun μ t)) := by
  simp only [quotientWeight, mul_smul, displacement_phase, charFun_phase]
  have hh (a b : ℝ) : Integrable (fun ω => phase ω a - phase ω b) μ :=
    (phase_integrable μ a).sub (phase_integrable μ b)
  rw [integral_smul, integral_sub (hh t (t-s)) (hh (t+s) t),
    integral_sub (phase_integrable μ t) (phase_integrable μ (t-s)),
    integral_sub (phase_integrable μ (t+s)) (phase_integrable μ t)]

variable {μ : Measure ℝ}

theorem currentLaw_charFun_limit (hi : Integrable (fun ω => ω^2) μ) (t : ℝ) :
    Tendsto (fun s => ∫ ω, quotientWeight s ω • phase ω t ∂μ) (𝓝[≠] 0)
      (𝓝 (charFun (currentLaw μ) t)) := by
  rw [charFun_phase, currentLaw_integral]
  refine tendsto_integral_filter_of_dominated_convergence (fun ω : ℝ => ω^2)
    (Eventually.of_forall fun s => ?_) (Eventually.of_forall fun s => ?_) hi
    (Eventually.of_forall fun ω => (quotientWeight_limit ω).smul_const _)
  · unfold quotientWeight displacement phase
    fun_prop
  · refine Eventually.of_forall fun ω => ?_
    rw [norm_smul, norm_phase, mul_one, Real.norm_of_nonneg (quotientWeight_nonneg _ _)]
    exact quotientWeight_le _ _

end Mbl.Transport
