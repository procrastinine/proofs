module

public import Quench.Thermal.Towers.Harmonics
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth interior cutoffs for the angular square

Center each angular variable at π. Smooth even functions supported
strictly inside the interval tend to one on its interior and decrease
on its positive half. Their cosine integrals are bounded by one and
decay by one inverse power with constants independent of the cutoff.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Real

namespace Quench.Tower

open MeasureTheory intervalIntegral
open scoped ContDiff

structure Interior (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  inside : tsupport f ⊆ Ioo (-π) π

theorem Interior.compact {f : ℝ → ℝ} (h : Interior f) : HasCompactSupport f :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport f) (h.inside.trans Ioo_subset_Icc_self)

def window (n : ℕ) (x : ℝ) := smoothTransition (J n * (π^2 - x^2) - 1)

def halfWave (n : ℕ) (y : ℝ) := (∫ x in (0:ℝ)..π, window n x * cos (y*x)) / π

theorem window_nonneg (n : ℕ) (x : ℝ) : 0 ≤ window n x := smoothTransition.nonneg _
theorem window_le (n : ℕ) (x : ℝ) : window n x ≤ 1 := smoothTransition.le_one _
theorem window_even (n : ℕ) (x : ℝ) : window n (-x) = window n x := by
  rw [window,window,neg_sq]
theorem window_end (n : ℕ) : window n π = 0 := by
  apply smoothTransition.zero_of_nonpos
  simp

theorem window_inside (n : ℕ) : Interior (window n) := by
  have hh : Continuous (fun x : ℝ => J n * (π^2-x^2) - 1) := by fun_prop
  refine ⟨smoothTransition.contDiff.comp (by fun_prop :
    ContDiff ℝ ∞ (fun x : ℝ => J n * (π^2-x^2) - 1)),?_⟩
  have ht : tsupport (window n) ⊆ {x | 0 ≤ J n * (π^2-x^2)-1} := by
    refine closure_minimal ?_ (isClosed_le continuous_const hh)
    intro x hx
    exact (lt_of_not_ge fun h => hx (smoothTransition.zero_of_nonpos h)).le
  intro x hx
  have he : 0 ≤ J n * (π^2-x^2)-1 := ht hx
  have hp : 0 < π^2-x^2 := pos_of_mul_pos_right (by linarith : 0 < J n * (π^2-x^2))
    (J_pos n).le
  exact ⟨by nlinarith [pi_pos],by nlinarith [pi_pos]⟩

theorem window_continuous (n : ℕ) : Continuous (window n) := (window_inside n).smooth.continuous

theorem window_limit {x : ℝ} (hx : x ∈ Ioo 0 π) :
    Tendsto (fun n => window n x) atTop (𝓝 1) := by
  have hp : 0 < π^2-x^2 := by nlinarith [hx.1,hx.2]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [J_tendsto.eventually (eventually_ge_atTop (2/(π^2-x^2)))] with n hn
  exact (smoothTransition.one_of_one_le (by linarith [(div_le_iff₀ hp).mp hn] :
    1 ≤ J n*(π^2-x^2)-1)).symm

theorem window_deriv (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : deriv (window n) x ≤ 0 := by
  have hh := ((((hasDerivAt_id' x).pow 2).const_sub (π^2)).const_mul (J n)).sub_const 1
  have hu : Differentiable ℝ smoothTransition :=
    (smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
  have hd := (hu _).hasDerivAt.comp x hh
  have hg : ((2:ℕ):ℝ) * x ^ (2-1:ℕ) * 1 ≥ 0 := by positivity
  exact hd.deriv.trans_le (mul_nonpos_of_nonneg_of_nonpos smoothTransition.monotone.deriv_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (J_pos _).le (neg_nonpos.mpr hg)))

theorem halfWave_le (n : ℕ) (y : ℝ) : |halfWave n y| ≤ 1 := by
  rw [halfWave,abs_div,abs_of_pos pi_pos,div_le_iff₀ pi_pos,one_mul]
  refine (abs_integral_le_integral_abs pi_pos.le).trans ?_
  have ht : Continuous (fun x => window n x * cos (y*x)) :=
    (window_continuous n).mul (continuous_cos.comp (continuous_const.mul continuous_id))
  refine (integral_mono_on pi_pos.le (ht.abs.intervalIntegrable _ _)
    ((continuous_const (y := (1:ℝ))).intervalIntegrable _ _) (fun x _ => ?_)).trans ?_
  · rw [abs_mul,abs_of_nonneg (window_nonneg _ _)]
    exact (mul_le_of_le_one_right (window_nonneg _ _) (abs_cos_le_one _)).trans (window_le _ _)
  simp

theorem halfWave_deriv (n : ℕ) (y : ℝ) :
    (∫ x in (0:ℝ)..π, deriv (window n) x * sin (y*x)) + y *
      (∫ x in (0:ℝ)..π, window n x * cos (y*x)) = 0 := by
  have hd := (window_inside n).smooth.differentiable (by simp)
  have hc := (window_inside n).smooth.continuous_deriv (by simp)
  have ht : Continuous (fun x => deriv (window n) x * sin (y*x)) :=
    hc.mul (continuous_sin.comp (continuous_const.mul continuous_id))
  have hu : Continuous (fun x => window n x * cos (y*x)) :=
    (window_continuous n).mul (continuous_cos.comp (continuous_const.mul continuous_id))
  have he (x : ℝ) (_hx : x ∈ uIcc 0 π) :
      HasDerivAt (fun x => window n x * sin (y*x))
        (deriv (window n) x * sin (y*x) + y * (window n x * cos (y*x))) x := by
    convert (hd x).hasDerivAt.mul (((hasDerivAt_id' x).const_mul y).sin) using 1
    ring
  have hh := integral_eq_sub_of_hasDerivAt he
    ((ht.intervalIntegrable _ _).add ((hu.intervalIntegrable _ _).const_mul y))
  rw [integral_add (ht.intervalIntegrable _ _) ((hu.intervalIntegrable _ _).const_mul y),
    intervalIntegral.integral_const_mul] at hh
  simpa only [window_end,zero_mul,mul_zero,sin_zero,sub_zero] using hh

theorem halfWave_decay (n : ℕ) (y : ℝ) : |y| * |halfWave n y| ≤ 1 := by
  have hd := (window_inside n).smooth.differentiable (by simp)
  have hc := (window_inside n).smooth.continuous_deriv (by simp)
  have ht : Continuous (fun x => deriv (window n) x * sin (y*x)) :=
    hc.mul (continuous_sin.comp (continuous_const.mul continuous_id))
  rw [halfWave,abs_div,abs_of_pos pi_pos,← mul_div_assoc,← abs_mul,div_le_iff₀ pi_pos,one_mul]
  have he := eq_neg_of_add_eq_zero_right (halfWave_deriv n y)
  rw [he,abs_neg]
  refine (abs_integral_le_integral_abs pi_pos.le).trans ?_
  refine (integral_mono_on pi_pos.le (ht.abs.intervalIntegrable _ _)
    (hc.neg.intervalIntegrable _ _) (fun x hx => ?_)).trans ?_
  · rw [abs_mul,abs_of_nonpos (window_deriv n hx.1)]
    exact mul_le_of_le_one_right (neg_nonneg.mpr (window_deriv n hx.1)) (abs_sin_le_one _)
  simp only [Pi.neg_apply]
  rw [intervalIntegral.integral_neg,integral_deriv_eq_sub (fun x _ => hd x)
    (hc.intervalIntegrable _ _),window_end]
  linarith [window_le n 0,two_le_pi]

end Quench.Tower
end
