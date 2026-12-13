module

public import Kpz.Profile.WaveStepSineBounds
public import Kpz.Profile.WaveStepAmplitude
public import Kpz.Profile.WaveStepTail

/-!
# Two cubic phases for the sine transform

For positive z substitute p = (zt)². The phases are then
z³t²(t+1) and z³t²(t−1). Writing the sine divided by t in
terms of sinc keeps the integrands continuous at all their zeros.
-/

@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory FourierTransform SchwartzMap
open scoped Topology ENNReal ContDiff

namespace Kpz.Profile.Step
namespace Sine

variable {z a r b t T : ℝ}

def arg (b a t : ℝ) := b*t^2*(t+a)

def branch (b a t : ℝ) := 2*b*t*(t+a)*sinc (arg b a t)

def centre (b : ℝ) := -(∫ t in (0:ℝ)..1, branch b (-1) t)

lemma branch_continuous (b a : ℝ) : Continuous (branch b a) :=
  (show Continuous (fun t : ℝ => 2*b*t*(t+a)) by fun_prop).mul
    (continuous_sinc.comp (show Continuous (arg b a) by unfold arg; fun_prop))

lemma mul_sinc (x : ℝ) : x * sinc x = sin x := by
  by_cases h : x = 0
  · simp [h]
  rw [sinc_of_ne_zero h]; field_simp

lemma branch_eq (b a : ℝ) (ht : t ≠ 0) :
    branch b a t = 2 * sin (arg b a t) / t := by
  rw [← mul_sinc,branch,eq_div_iff ht,arg]
  ring

private lemma split (hz : 0 < z) (ht : 0 ≤ t) :
    2 * (mix z ((z*t)^2) * (2*z^2*t)) = branch (z^3) 1 t - branch (z^3) (-1) t := by
  rcases ht.eq_or_lt with h|h
  · simp [← h,branch]
  have he : (z*t)^2 ≠ 0 := by positivity
  rw [branch_eq _ _ h.ne',branch_eq _ _ h.ne',mix,carrier_eq z he,
    three_halves (sq_nonneg _),Real.sqrt_sq (by positivity)]
  have h₁ : arg (z^3) 1 t = (z*t)^2*(z*t) + z*(z*t)^2 := by unfold arg; ring
  have h₂ : arg (z^3) (-1) t = (z*t)^2*(z*t) - z*(z*t)^2 := by unfold arg; ring
  rw [h₁,h₂,Real.sin_add,Real.sin_sub]
  field_simp
  ring

private lemma substitution (hz : 0 < z) (hT : 0 ≤ T) :
    2 * mixedIntegral ((z*T)^2) z =
      (∫ t in (0:ℝ)..T, branch (z^3) 1 t) - (∫ t in (0:ℝ)..T, branch (z^3) (-1) t) := by
  have hd (x : ℝ) : HasDerivAt (fun t => (z*t)^2) (2*z^2*x) x := by
    convert ((hasDerivAt_id' x).const_mul z).pow 2 using 1
    ring
  have he := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := T)
    (f' := fun x => 2*z^2*x) (g := mix z) (fun x _ => hd x)
    (by fun_prop) (mix_continuous.comp (continuous_const.prodMk continuous_id))
  simp only [mul_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0)] at he
  rw [mixedIntegral,← he,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub ((branch_continuous _ _).intervalIntegrable _ _)
      ((branch_continuous _ _).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hT]
  exact fun _ hx => split hz hx.1

lemma branches (hz : 0 < z) (hT : 1 ≤ T) :
    2 * mixedIntegral ((z*T)^2) z =
      (∫ t in (0:ℝ)..T, branch (z^3) 1 t) -
      (∫ t in (1:ℝ)..T, branch (z^3) (-1) t) + centre (z^3) := by
  rw [substitution hz (zero_le_one.trans hT),centre,
    ← intervalIntegral.integral_add_adjacent_intervals
      ((branch_continuous (z^3) (-1)).intervalIntegrable 0 1)
      ((branch_continuous _ _).intervalIntegrable 1 T)]
  ring

lemma arg_deriv (b a t : ℝ) : HasDerivAt (arg b a) (b*t*(3*t+2*a)) t := by
  convert (((hasDerivAt_id' t).pow 2).const_mul b).mul
    ((hasDerivAt_id' t).add_const a) using 1
  · rfl
  simp only [Pi.pow_apply]
  ring

lemma primitive_deriv (b a t : ℝ) :
    HasDerivAt (fun x => sineIntegral (arg b a x))
      (sinc (arg b a t) * (b*t*(3*t+2*a))) t :=
  (sineIntegral_deriv _).comp t (arg_deriv b a t)

end Sine
end Kpz.Profile.Step
