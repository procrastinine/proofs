module

public import Kpz.Profile.WaveStepBranches
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The branch with a turning point

On the interval from zero to two thirds, subtract the derivative
of the sine integral of the phase. The remainder is bounded by
1/(1−t). On the last third the original integrand is bounded by
2/t. Together the two errors cost at most log(27/4).
-/

@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory FourierTransform SchwartzMap
open scoped Topology ENNReal ContDiff

namespace Kpz.Profile.Step
namespace Sine

variable {z a r b t T : ℝ}

private def rem (b t : ℝ) := b*t^2*sinc (arg b (-1) t)

private lemma rem_continuous (b : ℝ) : Continuous (rem b) :=
  (show Continuous (fun t : ℝ => b*t^2) by fun_prop).mul
    (continuous_sinc.comp (show Continuous (arg b (-1)) by unfold arg; fun_prop))

private lemma rem_bound (b : ℝ) (ht : t < 1) : |rem b t| ≤ 1 / (1-t) := by
  have h : rem b t * (1-t) = -sin (arg b (-1) t) := by
    rw [← mul_sinc,rem,arg]
    ring
  rw [le_div_iff₀ (sub_pos.mpr ht),← abs_of_pos (sub_pos.mpr ht),← abs_mul,h,abs_neg]
  exact abs_sin_le_one _

private lemma left_bound (b : ℝ) :
    |∫ t in (0:ℝ)..2/3, rem b t| ≤ log 3 := by
  have h : (0:ℝ) ≤ 2/3 := by norm_num
  have hc : ContinuousOn (fun t => 1 / (1-t)) (uIcc (0:ℝ) (2/3)) := by
    rw [uIcc_of_le h]
    exact continuousOn_const.div (continuous_const.sub continuous_id).continuousOn
      (fun x hx => by dsimp; linarith [hx.2])
  refine (intervalIntegral.abs_integral_le_integral_abs h).trans
    ((intervalIntegral.integral_mono_on h ((rem_continuous b).abs.intervalIntegrable _ _)
      hc.intervalIntegrable fun x hx => rem_bound b (by linarith [hx.2])).trans_eq ?_)
  rw [intervalIntegral.integral_comp_sub_left (fun t => 1/t) 1,
    integral_one_div_of_pos (by norm_num) (by norm_num)]
  norm_num

private lemma right_bound (b : ℝ) :
    |∫ t in (2/3:ℝ)..1, branch b (-1) t| ≤ 2*log (3/2) := by
  have h : (2/3:ℝ) ≤ 1 := by norm_num
  have hc : ContinuousOn (fun t => 2 * (1 / t)) (uIcc (2/3:ℝ) 1) := by
    rw [uIcc_of_le h]
    exact continuousOn_const.mul (continuousOn_const.div continuousOn_id
      (fun x hx => by dsimp; linarith [hx.1]))
  refine (intervalIntegral.abs_integral_le_integral_abs h).trans
    ((intervalIntegral.integral_mono_on h ((branch_continuous b (-1)).abs.intervalIntegrable _ _)
      hc.intervalIntegrable ?_).trans_eq ?_)
  · intro t ht
    have hp : 0 < t := by linarith [ht.1]
    rw [branch_eq b (-1) hp.ne',abs_div,abs_mul,abs_of_pos hp,abs_two,
      ← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (by linarith [abs_sin_le_one (arg b (-1) t)]) hp.le
  rw [intervalIntegral.integral_const_mul,integral_one_div_of_pos (by norm_num) (by norm_num)]
  norm_num

private lemma left_integral (b : ℝ) :
    (∫ t in (0:ℝ)..2/3, branch b (-1) t) + (∫ t in (0:ℝ)..2/3, rem b t) =
      -sineIntegral (4*b/27) := by
  have hd (t : ℝ) : HasDerivAt (fun x => -sineIntegral (-arg b (-1) x))
      (branch b (-1) t + rem b t) t := by
    have he : HasDerivAt (fun x => -arg b (-1) x) (-(b*t*(3*t+2*(-1)))) t :=
      (arg_deriv b (-1) t).neg
    convert ((sineIntegral_deriv _).comp t he).neg using 1
    · rfl
    rw [sinc_neg,branch,rem]
    ring
  rw [← intervalIntegral.integral_add ((branch_continuous _ _).intervalIntegrable _ _)
    ((rem_continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (((branch_continuous _ _).intervalIntegrable _ _).add
        ((rem_continuous _).intervalIntegrable _ _)),
    show -arg b (-1) (2/3) = 4*b/27 by unfold arg; ring]
  simp [arg,sineIntegral]

private lemma logs : log 3 + 2*log (3/2) ≤ 2 := by
  rw [two_mul,← log_mul (by norm_num) (by norm_num),← log_mul (by norm_num) (by norm_num),log_le_iff_le_exp (by norm_num),
    show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
  nlinarith [Real.exp_one_gt_d9]

theorem centre_main (b : ℝ) : |centre b - sineIntegral (4*b/27)| ≤ 2 := by
  rw [centre,← intervalIntegral.integral_add_adjacent_intervals
    ((branch_continuous _ _).intervalIntegrable 0 (2/3))
    ((branch_continuous _ _).intervalIntegrable (2/3) 1)]
  have he := left_integral b
  exact abs_le.mpr (by constructor <;> linarith [logs,(abs_le.mp (left_bound b)).1,
    (abs_le.mp (left_bound b)).2,(abs_le.mp (right_bound b)).1,
    (abs_le.mp (right_bound b)).2])

lemma centre_nonneg (hb : 0 ≤ b) (h : 4*b/27 ≤ π) : 0 ≤ centre b := by
  rw [centre,← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_nonneg zero_le_one
  intro t ht
  rcases ht.1.eq_or_lt with he|hp
  · simp [branch,← he]
  have he : -arg b (-1) t = b*(t^2*(1-t)) := by unfold arg; ring
  have h₀ : 0 ≤ -arg b (-1) t := by rw [he]; have := ht.2; positivity
  have h₁ : -arg b (-1) t ≤ π := by
    rw [he]
    refine le_trans ?_ h
    rw [show 4*b/27 = b*(4/27) by ring]
    exact mul_le_mul_of_nonneg_left (by
      nlinarith [mul_nonneg (sq_nonneg (t-2/3)) (by positivity : 0 ≤ t+1/3)]) hb
  rw [branch_eq b (-1) hp.ne',← neg_div,← mul_neg,← sin_neg]
  exact div_nonneg (mul_nonneg (by norm_num) (sin_nonneg_of_nonneg_of_le_pi h₀ h₁)) hp.le

lemma centre_small (hb : 0 ≤ b) : |centre b| ≤ 2*b := by
  rw [centre,abs_neg,← Real.norm_eq_abs]
  have he : ∀ t ∈ uIoc (0:ℝ) 1, ‖branch b (-1) t‖ ≤ 2*b := by
    rw [uIoc_of_le zero_le_one]
    intro t ht
    rw [Real.norm_eq_abs,branch,abs_mul,abs_mul,abs_mul,abs_of_nonneg (mul_nonneg
      (by norm_num) hb),abs_of_nonneg ht.1.le,abs_of_nonpos (by linarith [ht.2] : t + -1 ≤ 0)]
    exact (mul_le_of_le_one_right (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hb) ht.1.le) (by linarith [ht.2]))
      (abs_sinc_le_one _)).trans ((mul_le_of_le_one_right (mul_nonneg
        (mul_nonneg (by norm_num) hb) ht.1.le) (by linarith [ht.1])).trans
          (mul_le_of_le_one_right (mul_nonneg (by norm_num) hb) ht.2))
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const he

end Sine
end Kpz.Profile.Step
