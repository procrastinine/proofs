module

public import Mbl.LateTime.Window
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The current response from positive averages of density changes

In a frequency mode ω the current carries a factor iω relative
to the density. The resolvent weight on its square can be bounded
using the squared change at time 1/η and its average through 1/η.
Both terms are positive and the comparison is uniform in ω.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace Mbl.Transport

open Mbl.LateTime

def displacement (ω t : ℝ) : ℝ := ‖phase ω t - 1‖ ^ 2

/-- The exponential regularization kernel times the squared
multiplier of the density-to-current map. -/
def currentKernel (η ω : ℝ) := η / (η^2 + ω^2) * ω^2

lemma displacement_continuous : Continuous (Function.uncurry displacement) := by
  unfold Function.uncurry displacement phase
  fun_prop

lemma displacement_nonneg (ω t : ℝ) : 0 ≤ displacement ω t := sq_nonneg _

lemma displacement_le (ω t : ℝ) : displacement ω t ≤ 4 := by
  have h : ‖phase ω t - 1‖ ≤ 2 :=
    (norm_sub_le _ _).trans_eq (by rw [norm_phase, norm_one]; norm_num)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by norm_num)

lemma displacement_eq (ω t : ℝ) : displacement ω t = 2 - 2*(phase ω t).re := by
  rw [displacement, Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
    norm_phase, map_one, map_one, mul_one]
  ring

lemma mean_displacement {T : ℝ} (hT : 0 < T) (ω : ℝ) :
    mean (displacement ω) T = 2 - 2 * (mean (phase ω) T).re := by
  have he : displacement ω = fun t => 2 - 2 * Complex.reCLM (phase ω t) :=
    funext (displacement_eq ω)
  have hg : Continuous (fun t => 2 * Complex.reCLM (phase ω t)) :=
    continuous_const.mul (Complex.reCLM.continuous.comp (continuous_phase ω))
  rw [he, mean_sub continuous_const hg, mean_const hT]
  have hm := mean_map (continuous_phase ω) Complex.reCLM T
  change 2 - _ = 2 - 2 * Complex.reCLM (mean (phase ω) T)
  rw [← hm, mean, mean, intervalIntegral.integral_const_mul]
  simp only [smul_eq_mul]
  ring

lemma mean_displacement_lower {T : ℝ} (hT : 0 < T) (ω : ℝ) :
    (1 - ‖mean (phase ω) T‖)^2 ≤ mean (displacement ω) T := by
  have hm : ‖mean (phase ω) T‖ ≤ 1 :=
    mean_interval_bound hT (fun t _ => (norm_phase ω t).le)
  rw [mean_displacement hT]
  nlinarith [Complex.re_le_norm (mean (phase ω) T), norm_nonneg (mean (phase ω) T)]

lemma endpoint_displacement {η : ℝ} (hη : 0 < η) (ω : ℝ) :
    η^2 * displacement ω η⁻¹ = ω^2 * ‖mean (phase ω) η⁻¹‖^2 := by
  by_cases h : ω = 0
  · simp [h, displacement]
  rw [displacement, mean, inv_inv, integral_phase h, norm_smul,
    Real.norm_of_nonneg hη.le, norm_div, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, Complex.norm_I, mul_one, mul_pow, div_pow, sq_abs]
  field_simp

private lemma resolvent_le {η ω q a b : ℝ} (hη : 0 < η)
    (ha : η^2 * a = ω^2 * q^2) (hb : (1-q)^2 ≤ b) :
    currentKernel η ω ≤ η * (a + b) := by
  have h₁ : 0 < η^2 + ω^2 := by positivity
  have h₂ : η^2*ω^2 ≤ (η^2 + ω^2) * (ω^2*q^2 + η^2*(1-q)^2) := by
    nlinarith only [sq_nonneg ((η^2 + ω^2)*q - η^2)]
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left
    (add_le_add ha.symm.le (mul_le_mul_of_nonneg_left hb (sq_nonneg _))) h₁.le)
  rw [← mul_add, mul_left_comm (η^2 + ω^2)] at h₃
  have h₄ := le_of_mul_le_mul_left h₃ (by positivity : 0 < η^2)
  rw [currentKernel, div_mul_eq_mul_div, div_le_iff₀ h₁, mul_assoc, mul_comm (a+b)]
  exact mul_le_mul_of_nonneg_left h₄ hη.le

theorem currentKernel_le {η : ℝ} (hη : 0 < η) (ω : ℝ) :
    currentKernel η ω ≤ η * (displacement ω η⁻¹ + mean (displacement ω) η⁻¹) :=
  resolvent_le hη (endpoint_displacement hη ω) (mean_displacement_lower (inv_pos.mpr hη) ω)

lemma currentKernel_nonneg {η : ℝ} (hη : 0 ≤ η) (ω : ℝ) : 0 ≤ currentKernel η ω := by
  unfold currentKernel
  positivity

lemma currentKernel_bound {η : ℝ} (hη : 0 < η) (ω : ℝ) : currentKernel η ω ≤ η := by
  rw [currentKernel, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hη.le

end Mbl.Transport
