module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.LinearCombination

/-!
# Angular coefficients of a centred drift

The coefficients include the third power of the sine arising in the
semicircle integral. A second-order recurrence, applied twice, will give
the first terms of the rational expansion without interchanging a
series and an integral. The third coefficient has a smaller integral
than the general estimate gives.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory

namespace Kpz.Profile.UniformColour.Certificate.Angular

/-- The coefficient with index k has frequency k+2. -/
def harmonic (m θ : ℝ) :=
  (cos θ * sin (m*θ) - m*sin θ * cos (m*θ))/2

lemma harmonic_continuous (m : ℝ) : Continuous (harmonic m) := by
  unfold harmonic
  fun_prop

lemma harmonic_bound (m θ : ℝ) (hm : 0 ≤ m) :
    |harmonic m θ| ≤ (|cos θ| + m* |sin θ|)/2 := by
  rw [harmonic,abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
  rw [abs_mul,abs_mul,abs_of_nonneg hm]
  exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)

private lemma abs_cos_integral : (∫ θ in (0:ℝ)..π, |cos θ|) = 2 := by
  have hi (a b : ℝ) : IntervalIntegrable (fun θ => |cos θ|) volume a b :=
    continuous_cos.abs.intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (π/2)) (hi _ π)]
  have he : (∫ θ in (0:ℝ)..π/2, |cos θ|) = ∫ θ in (0:ℝ)..π/2, cos θ := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by positivity)]
    intro θ hθ
    exact abs_of_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith only [hθ.1,pi_pos],hθ.2⟩)
  have hf : (∫ θ in π/2..π, |cos θ|) = ∫ θ in π/2..π, -cos θ := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by linarith only [pi_pos])]
    intro θ hθ
    exact abs_of_nonpos (cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith only [hθ.2,pi_pos]))
  rw [he,hf,intervalIntegral.integral_neg,integral_cos,integral_cos,sin_pi_div_two,sin_zero,sin_pi]
  norm_num

lemma harmonic_integral {m : ℝ} (hm : 0 ≤ m) :
    (∫ θ in (0:ℝ)..π, |harmonic m θ|) ≤ 1 + m := by
  let h := fun θ : ℝ => (|cos θ| + m*sin θ)/2
  have hc : Continuous h := by unfold h; fun_prop
  refine (intervalIntegral.integral_mono_on pi_pos.le
    ((harmonic_continuous m).abs.intervalIntegrable (0:ℝ) π)
    (hc.intervalIntegrable _ _) ?_).trans_eq ?_
  · intro θ hθ
    simpa only [h,abs_of_nonneg (sin_nonneg_of_mem_Icc hθ)] using harmonic_bound m θ hm
  unfold h
  rw [intervalIntegral.integral_div,intervalIntegral.integral_add
    (continuous_cos.abs.intervalIntegrable _ _)
    ((show Continuous (fun θ => m*sin θ) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,abs_cos_integral,integral_sin,cos_zero,cos_pi]
  ring

lemma harmonic_two (θ : ℝ) : harmonic 2 θ = sin θ^3 := by
  rw [harmonic,sin_two_mul,cos_two_mul]
  linear_combination -sin θ * sin_sq_add_cos_sq θ

lemma harmonic_three (θ : ℝ) : harmonic 3 θ = 4 * cos θ * sin θ^3 := by
  rw [harmonic,sin_three_mul,cos_three_mul]
  linear_combination -6*cos θ*sin θ * sin_sq_add_cos_sq θ

lemma harmonic_five (θ : ℝ) : harmonic 5 θ = (32*cos θ^3 - 12*cos θ)*sin θ^3 := by
  rw [harmonic,show (5:ℝ)*θ = 3*θ+2*θ by ring,sin_add,cos_add,
    sin_three_mul,cos_three_mul,sin_two_mul,cos_two_mul]
  linear_combination (cos θ * sin θ * (9-16*cos θ^2-20*sin θ^2)) * sin_sq_add_cos_sq θ

private def poly (t : ℝ) := (32*t^3-12*t)*(1-t^2)

private def prim (t : ℝ) := 11*t^4-6*t^2-16/3*t^6

private lemma poly_integral (a b : ℝ) : (∫ t in a..b, poly t) = prim b - prim a := by
  have hi : Continuous poly := by unfold poly; fun_prop
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (hi.intervalIntegrable _ _)
  intro t _
  have ht := hasDerivAt_id' t
  convert (((ht.pow 4).const_mul 11).sub ((ht.pow 2).const_mul 6)).sub
    ((ht.pow 6).const_mul (16/3)) using 1
  · rfl
  · unfold poly
    norm_num
    ring

private lemma poly_abs_integral : (∫ t in (-1:ℝ)..1, |poly t|) = 157/48 := by
  let a := √(3/8:ℝ)
  have hp : 0 < a := by unfold a; positivity
  have hs : a^2 = 3/8 := Real.sq_sqrt (by norm_num)
  have hu : a ≤ 1 := by nlinarith only [hs]
  have hi (u v : ℝ) : IntervalIntegrable (fun t => |poly t|) volume u v := by
    apply Continuous.intervalIntegrable
    unfold poly
    fun_prop
  have h₁ : (∫ t in (0:ℝ)..a, |poly t|) = ∫ t in (0:ℝ)..a, -poly t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hp.le]
    intro t ht
    have ht' := (pow_le_pow_left₀ ht.1 ht.2 2).trans_eq hs
    apply abs_of_nonpos
    unfold poly
    apply mul_nonpos_of_nonpos_of_nonneg _ (by linarith only [ht'])
    linarith only [mul_le_mul_of_nonneg_left ht' ht.1]
  have h₂ : (∫ t in a..1, |poly t|) = ∫ t in a..1, poly t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hu]
    intro t ht
    have ht₀ := hp.le.trans ht.1
    have ht' := hs.symm.trans_le (pow_le_pow_left₀ hp.le ht.1 2)
    apply abs_of_nonneg
    unfold poly
    apply mul_nonneg _ (sub_nonneg.mpr (pow_le_one₀ ht₀ ht.2))
    linarith only [mul_le_mul_of_nonneg_left ht' ht₀]
  have h₃ : (∫ t in (-1:ℝ)..0, |poly t|) = ∫ t in (0:ℝ)..1, |poly t| := by
    have h := intervalIntegral.integral_comp_neg (a:=(0:ℝ)) (b:=1) (fun t => |poly t|)
    rw [neg_zero] at h
    rw [← h]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [show poly (-t) = -poly t by unfold poly; ring, abs_neg]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ 0) (hi 0 _),h₃,
    ← intervalIntegral.integral_add_adjacent_intervals (hi _ a) (hi a _),
    h₁,h₂,intervalIntegral.integral_neg,poly_integral,poly_integral]
  unfold prim
  rw [show a^4=(a^2)^2 by ring,show a^6=(a^2)^3 by ring,hs]
  norm_num

lemma harmonic_five_integral :
    (∫ θ in (0:ℝ)..π, |harmonic 5 θ|) = 157/48 := by
  have hg : Continuous (fun t => |poly t|) := by unfold poly; fun_prop
  have h := intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=π)
    (fun x _ => Real.hasDerivAt_cos x) continuous_sin.neg.continuousOn hg
  rw [cos_zero,cos_pi,intervalIntegral.integral_symm (-1) 1,poly_abs_integral] at h
  rw [← neg_inj,← h,← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le pi_pos.le]
  intro θ hθ
  have hs := Real.sin_nonneg_of_mem_Icc hθ
  simp only [Function.comp_apply,harmonic_five,poly,← Real.sin_sq,abs_mul,abs_pow,
    abs_of_nonneg hs]
  ring


def term (j l θ : ℝ) := harmonic (2*j+3) θ - l * harmonic (2*j+2) θ

lemma term_continuous (j l : ℝ) : Continuous (term j l) := by
  unfold term harmonic
  fun_prop

lemma term_bound {l j : ℝ} (hj : j ∈ Icc (0:ℝ) 4) (hl : |l| ≤ 1/200) (θ : ℝ) :
    |term j l θ| ≤ 6.03 := by
  have h₁ := harmonic_bound (2*j+3) θ (by linarith only [hj.1])
  have h₂ := harmonic_bound (2*j+2) θ (by linarith only [hj.1])
  have hs := abs_sin_le_one θ
  have hc := abs_cos_le_one θ
  have h₃ : |harmonic (2*j+2) θ| ≤ 5.5 := by
    linarith only [h₂,hc,hj.2,mul_le_mul_of_nonneg_left hs (by linarith only [hj.1] : 0 ≤ 2*j+2)]
  unfold term
  apply (abs_sub _ _).trans
  rw [abs_mul]
  linarith only [h₁,hc,hj.2,mul_le_mul_of_nonneg_left hs (by linarith only [hj.1] : 0 ≤ 2*j+3),
    mul_le_mul hl h₃ (abs_nonneg _) (by norm_num)]

lemma term_integral {j l : ℝ} (hj : 0 ≤ j) (hl : |l| ≤ 1/200) :
    (∫ θ in (0:ℝ)..π, |term j l θ|) ≤
      (∫ θ in (0:ℝ)..π, |harmonic (2*j+3) θ|) + (1/200) * (1+(2*j+2)) := by
  have h₁ := (harmonic_continuous (2*j+3)).abs
  have h₂ : Continuous (fun θ => |l| * |harmonic (2*j+2) θ|) :=
    continuous_const.mul (harmonic_continuous _).abs
  refine (intervalIntegral.integral_mono_on pi_pos.le
    ((term_continuous j l).abs.intervalIntegrable (0:ℝ) π)
    ((h₁.add h₂).intervalIntegrable _ _) ?_).trans ?_
  · intro θ _
    simp only [Pi.add_apply,term,← abs_mul]
    exact abs_sub _ _
  simp only [Pi.add_apply]
  rw [intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (harmonic_integral (by linarith only [hj] : 0 ≤ 2*j+2)) (abs_nonneg l) |>.trans
    (mul_le_mul_of_nonneg_right hl (by linarith only [hj])))

end Kpz.Profile.UniformColour.Certificate.Angular
