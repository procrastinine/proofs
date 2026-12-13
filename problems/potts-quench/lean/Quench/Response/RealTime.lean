module

public import Quench.Response.Euclidean
public import Quench.Response.Power
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Real-time response

Starting with a measurement of the power law in imaginary time, we compute the
regularized Fourier integral and its limit away from the two fronts. This determines
the sign and amplitude of the commutator throughout the interior of the cone.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory Topology Complex
open scoped NNReal ENNReal

namespace Quench

variable {μ : Measure Cone} {x A : ℝ}

/-- The Euclidean product formula determines the complex transform in both variables. -/
theorem transform_power (hx : 0 < x) (hx' : x < 2)
    {s t : ℂ} (hs : 0 < s.re) (ht : 0 < t.re) :
    transform (powerSpectrum x) s t = s ^ (↑(-x) : ℂ) * t ^ (↑(-x) : ℂ) := by
  have hμ := powerSpectrum_integrable hx hx'
  have hc {z : ℂ} (hz : 0 < z.re) :
      AnalyticAt ℂ (fun w : ℂ => w ^ (↑(-x) : ℂ)) z :=
    analyticAt_id.cpow analyticAt_const (mem_slitPlane_iff.mpr (Or.inl hz))
  have hreal (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
      transform (powerSpectrum x) u v = (u : ℂ) ^ (↑(-x) : ℂ) * (v : ℂ) ^ (↑(-x) : ℂ) := by
    rw [transform_real, laplace_power hx hu hv, Real.mul_rpow hu.le hv.le,
      ofReal_mul, ofReal_cpow hu.le, ofReal_cpow hv.le]
  refine analytic_eq_right (F := fun w => transform (powerSpectrum x) s w)
    (G := fun w => s ^ (↑(-x) : ℂ) * w ^ (↑(-x) : ℂ))
    (fun _ hw => transform_analytic hμ (s := fun _ => s) (t := id)
      analyticAt_const analyticAt_id hs hw)
    (fun _ hw => analyticAt_const.fun_mul (hc hw)) ?_ t ht
  intro v hv
  exact analytic_eq_right (F := fun z => transform (powerSpectrum x) z v)
    (G := fun z => z ^ (↑(-x) : ℂ) * (v : ℂ) ^ (↑(-x) : ℂ))
    (fun _ hz => transform_analytic hμ (s := id) (t := fun _ => (v : ℂ))
      analyticAt_id analyticAt_const hz hv)
    (fun _ hz => (hc hz).fun_mul analyticAt_const) (fun u hu => hreal u v hu hv) s hs

def regularized (μ : Measure Cone) (σ X T : ℝ) : ℂ :=
  correlation μ X ((T : ℂ) - σ * I)

/-- Multiplication of the commutator by i gives minus twice the imaginary part. -/
def response (μ : Measure Cone) (σ X T : ℝ) : ℝ :=
  -2 * (regularized μ σ X T).im

def branch (x σ y : ℝ) : ℂ := ((σ : ℂ) + y * I) ^ (↑(-x) : ℂ)

theorem regularized_power (hx : 0 < x) (hx' : x < 2) (hA : 0 ≤ A)
    {σ : ℝ} (hσ : 0 < σ) (X T : ℝ) :
    regularized (ENNReal.ofReal A • powerSpectrum x) σ X T =
      A * (branch x σ (T-X) * branch x σ (T+X)) := by
  rw [regularized, correlation,
    show ((T : ℂ) - σ * I - X) * I = σ + ↑(T-X) * I by
      rw [ofReal_sub, sub_mul, sub_mul, mul_assoc, I_mul_I]; ring,
    show ((T : ℂ) - σ * I + X) * I = σ + ↑(T+X) * I by
      rw [ofReal_add, add_mul, sub_mul, mul_assoc, I_mul_I]; ring]
  rw [transform, integral_smul_measure, ENNReal.toReal_ofReal hA, real_smul]
  congr 1
  exact transform_power hx hx' (by simpa using hσ) (by simpa using hσ)

theorem branch_tendsto (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    Tendsto (fun σ => branch x σ y) (𝓝[>] 0) (𝓝 (branch x 0 y)) := by
  have h : Continuous (fun σ : ℝ => (σ : ℂ) + y * I) := by fun_prop
  exact ((h.tendsto 0).mono_left nhdsWithin_le_nhds).cpow tendsto_const_nhds
    (mem_slitPlane_iff.mpr (Or.inr (by simpa)))

def edgePhase (x y : ℝ) : ℝ := if 0 < y then -(Real.pi * x / 2) else Real.pi * x / 2

theorem branch_zero (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    branch x 0 y = (↑(|y| ^ (-x)) : ℂ) * exp (↑(edgePhase x y) * I) := by
  rw [branch, ofReal_zero, zero_add, cpow_def_of_ne_zero
    (mul_ne_zero (ofReal_ne_zero.mpr hy) I_ne_zero), Real.rpow_def_of_pos (abs_pos.mpr hy),
    ofReal_exp, ← Complex.exp_add]
  congr 1
  rcases lt_or_gt_of_ne hy with hn | hp
  · rw [edgePhase, ite_eq_right (not_lt.mpr hn.le), abs_of_neg hn,
      show (y : ℂ) * I = -I * ↑(-y) by rw [ofReal_neg]; ring,
      log_mul_ofReal (-y) (neg_pos.mpr hn) _ (neg_ne_zero.mpr I_ne_zero), log_neg_I]
    push_cast
    ring
  · rw [edgePhase, ite_eq_left hp, abs_of_pos hp, mul_comm (y : ℂ), log_mul_ofReal y hp _ I_ne_zero,
      log_I]
    push_cast
    ring

/-- The real kernel inside either time cone and its zero extension outside. -/
def commutator (x X T : ℝ) : ℝ :=
  if |X| < |T| then
    (if 0 < T then 1 else -1) * 2 * Real.sin (Real.pi * x) * (T ^ 2 - X ^ 2) ^ (-x)
  else 0

theorem commutator_eq_phase (x : ℝ) {X T : ℝ} (hm : T-X ≠ 0) (hp : T+X ≠ 0) :
    -2 * (branch x 0 (T-X) * branch x 0 (T+X)).im = commutator x X T := by
  rw [branch_zero x hm, branch_zero x hp, mul_mul_mul_comm, ← ofReal_mul,
    ← Real.mul_rpow (abs_nonneg _) (abs_nonneg _), ← abs_mul, ← Complex.exp_add, ← add_mul,
    ← ofReal_add, im_ofReal_mul, exp_ofReal_mul_I_im,
    show (T-X)*(T+X) = T^2-X^2 by ring]
  unfold edgePhase commutator
  rcases lt_or_gt_of_ne hm with hm | hm <;> rcases lt_or_gt_of_ne hp with hp | hp
  · have hT : T < 0 := by linarith
    have hX : |X| < |T| := by rw [abs_of_neg hT, abs_lt]; constructor <;> linarith
    have hq : 0 < T^2-X^2 := by nlinarith [mul_pos_of_neg_of_neg hm hp]
    rw [ite_eq_right (not_lt.mpr hm.le), ite_eq_right (not_lt.mpr hp.le),
      ite_eq_left hX, ite_eq_right (not_lt.mpr hT.le), abs_of_pos hq,
      show Real.pi*x/2 + Real.pi*x/2 = Real.pi*x by ring]
    ring
  · have hX : |T| < |X| := by
      rw [abs_of_pos (show 0 < X by linarith), abs_lt]; constructor <;> linarith
    rw [ite_eq_right (not_lt.mpr hm.le), ite_eq_left hp, ite_eq_right (not_lt.mpr hX.le),
      add_neg_cancel, Real.sin_zero, mul_zero, mul_zero]
  · have hX : |T| < |X| := by
      rw [abs_of_neg (show X < 0 by linarith), abs_lt]; constructor <;> linarith
    rw [ite_eq_left hm, ite_eq_right (not_lt.mpr hp.le), ite_eq_right (not_lt.mpr hX.le),
      neg_add_cancel, Real.sin_zero, mul_zero, mul_zero]
  · have hT : 0 < T := by linarith
    have hX : |X| < |T| := by rw [abs_of_pos hT, abs_lt]; constructor <;> linarith
    have hq : 0 < T^2-X^2 := by nlinarith [mul_pos hm hp]
    rw [ite_eq_left hm, ite_eq_left hp, ite_eq_left hX, ite_eq_left hT, abs_of_pos hq,
      show -(Real.pi*x/2) + -(Real.pi*x/2) = -(Real.pi*x) by ring, Real.sin_neg]
    ring

theorem commutator_pos (hx : 0 < x) (hx' : x < 1) {X T : ℝ} (h : |X| < T) :
    0 < commutator x X T := by
  have hT : 0 < T := (abs_nonneg _).trans_lt h
  have hq : 0 < T^2-X^2 := by
    nlinarith [sq_abs X, mul_pos (sub_pos.mpr h) (add_pos_of_pos_of_nonneg hT (abs_nonneg X))]
  have hp := Real.pi_pos
  have hs := Real.sin_pos_of_pos_of_lt_pi (mul_pos hp hx) (by nlinarith : Real.pi*x < Real.pi)
  rw [commutator, abs_of_pos hT, ite_eq_left h, ite_eq_left hT]
  positivity

theorem response_power (hx : 0 < x) (hx' : x < 2) (hA : 0 ≤ A)
    {X T : ℝ} (hm : T-X ≠ 0) (hp : T+X ≠ 0) :
    Tendsto (fun σ => response (ENNReal.ofReal A • powerSpectrum x) σ X T)
      (𝓝[>] 0) (𝓝 (A * commutator x X T)) := by
  have h := ((branch_tendsto x hm).mul (branch_tendsto x hp)).const_mul (A : ℂ)
  have hj := ((continuous_im.tendsto _).comp h).const_mul (-2 : ℝ)
  rw [im_ofReal_mul, mul_left_comm (-2 : ℝ) A, commutator_eq_phase x hm hp] at hj
  refine hj.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  rw [response, regularized_power hx hx' hA hσ]
  rfl

/-- Discrete Euclidean calibration determines the real-time commutator away from
the two fronts. The spatial argument can be replaced by X - γT in a drifting frame. -/
theorem response_universality (hμ : Integrable weight μ) (hf : Spacelike μ)
    {c a d : ℝ} (hx : 0 < x) (hx' : x < 2) (hc : 0 < c) (ha : 0 < a)
    (hd : 0 < d) (hA : 0 ≤ A)
    (hm : ∀ k : ℕ, autocorrelation μ c (a + k * d) = A * (a + k * d) ^ (-2*x))
    {X T : ℝ} (hl : T-X ≠ 0) (hr : T+X ≠ 0) :
    Tendsto (fun σ => response μ σ X T) (𝓝[>] 0) (𝓝 (A * commutator x X T)) := by
  rw [power_law_spectrum hμ (hf.front hμ) hx hx' hc ha hd hA hm]
  exact response_power hx hx' hA hl hr

end Quench
end
