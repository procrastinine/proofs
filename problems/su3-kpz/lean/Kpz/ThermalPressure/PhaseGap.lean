import Kpz.ThermalPressure.PhaseMoment
import Kpz.ThermalPressure.StripRow
import Kpz.Profile.WaveAngleStep

/-!
# The change of angle between two parallel lines
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut
open scoped Topology BigOperators

open Metric Set
open scoped ComplexConjugate

namespace Kpz.ThermalPressure

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {F : Ω → ℂ → ℂ} {t T B K L : ℝ} {z : ℂ}

open Angle


namespace PhaseEnergy

attribute [local irreducible] stripPhase pathDerivative

open Jet.Strip

/-- Second difference across the strip in the real part of a lift. -/
def gap (f : ℂ → ℂ) (t x : ℝ) := sides f t x - 2*(f x).re

/-- Derivative with respect to the strip width. -/
def rate (f : ℂ → ℂ) (t x : ℝ) :=
  ((pathDerivative f (edge x (-t/2))).im - (pathDerivative f (edge x (t/2))).im)/2

def excess (f : ℂ → ℂ) (t x : ℝ) := 1 - Real.cos (gap f t x)

lemma excess_bounds (f : ℂ → ℂ) (t x : ℝ) : excess f t x ∈ Icc (0:ℝ) 2 :=
  ⟨sub_nonneg.mpr (cos_le_one _),by unfold excess; linarith [neg_one_le_cos (gap f t x)]⟩

lemma gap_zero (f : ℂ → ℂ) (x : ℝ) : gap f 0 x = 0 := by
  simp [gap,sides,edge,two_mul]

lemma lower {x : ℝ} (ht : |t| < 1) : edge x (-t/2) ∈ strip := by
  change |(edge x (-t/2)).im| < 1/2
  rw [edge_im,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith

lemma upper {x : ℝ} (ht : |t| < 1) : edge x (t/2) ∈ strip := by
  change |(edge x (t/2)).im| < 1/2
  rw [edge_im,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith

variable {f : ℂ → ℂ}

lemma vertical_deriv (h : AnalyticOnNhd ℂ f strip) (x : ℝ) {y : ℝ} (hy : edge x y ∈ strip) :
    HasDerivAt (fun s : ℝ => (f (edge x s)).re) (-(deriv f (edge x y)).im) y := by
  have hd := (h _ hy).differentiableAt.hasDerivAt
  have he := (hasDerivAt_mul_const (x:=(y:ℂ)) Complex.I).const_add (x:ℂ)
  have hh := (hd.comp (y:ℂ) he).real_of_complex
  simpa only [Complex.mul_I_re,Function.comp_def,edge] using hh

lemma gap_derivative (h : AnalyticOnNhd ℂ f strip) (x : ℝ) (ht : |t| < 1) :
    HasDerivAt (fun u => gap f u x) (rate f t x) t := by
  have hl := vertical_deriv h x (lower ht)
  have hr := vertical_deriv h x (upper ht)
  have hh := (hl.comp t ((hasDerivAt_id' t).neg.div_const 2)).add
    (hr.comp t ((hasDerivAt_id' t).div_const 2))
  have hl' : edge x (-t/2) ∈ strip := lower ht
  have hr' : edge x (t/2) ∈ strip := upper ht
  rw [rate,pathDerivative_eq (h _ hl').differentiableAt,pathDerivative_eq (h _ hr').differentiableAt]
  simp only [gap,sides,Complex.add_re]
  exact (hh.sub_const _).congr_deriv (by ring)

lemma rate_bound (h : AnalyticOnNhd ℂ f strip) (x : ℝ) (ht : |t| < 1) :
    |rate f t x| ≤ (‖deriv f (edge x (-t/2))‖+‖deriv f (edge x (t/2))‖)/2 := by
  have hl' : edge x (-t/2) ∈ strip := lower ht
  have hr' : edge x (t/2) ∈ strip := upper ht
  rw [rate,pathDerivative_eq (h _ hl').differentiableAt,pathDerivative_eq (h _ hr').differentiableAt,
    abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add (Complex.abs_im_le_norm _)
    (Complex.abs_im_le_norm _))) (by norm_num)

lemma excess_integral (h : AnalyticOnNhd ℂ f strip) (hT : 0 ≤ T) (ht : T < 1) (x : ℝ) :
    (∫ t in Ioc 0 T, excess f t x * rate f t x) = Angle.defect (gap f T x) := by
  have ha (s) (hs : s ∈ uIcc 0 T) : |s| < 1 := by
    rw [uIcc_of_le hT] at hs
    exact (abs_of_nonneg hs.1).trans_lt (hs.2.trans_lt ht)
  have hd (s) (hs : s ∈ uIcc 0 T) :
      HasDerivAt (fun t => Angle.defect (gap f t x)) (excess f s x * rate f s x) s := by
    have hq := gap_derivative h x (ha _ hs)
    rw [excess,sub_mul,one_mul]
    exact hq.sub hq.sin
  have hi : IntervalIntegrable (fun t => excess f t x * rate f t x) volume 0 T := by
    have hp : ContinuousOn (pathDerivative f) strip :=
      h.deriv.continuousOn.congr (fun z hz => pathDerivative_eq (h _ hz).differentiableAt)
    have hn : ContinuousOn (fun t => pathDerivative f (edge x (-t/2))) (uIcc 0 T) :=
      hp.comp (show ContinuousOn (fun t => edge x (-t/2)) _ by unfold edge;fun_prop)
        (fun t hs => lower (ha t hs))
    have hq : ContinuousOn (fun t => pathDerivative f (edge x (t/2))) (uIcc 0 T) :=
      hp.comp (show ContinuousOn (fun t => edge x (t/2)) _ by unfold edge;fun_prop)
        (fun t hs => upper (ha t hs))
    have hc : ContinuousOn (fun t => gap f t x) (uIcc 0 T) :=
      fun s hs => (gap_derivative h x (ha _ hs)).continuousAt.continuousWithinAt
    exact ContinuousOn.intervalIntegrable ((continuousOn_const.sub (continuous_cos.comp_continuousOn hc)).mul
      (((Complex.continuous_im.comp_continuousOn hn).sub
        (Complex.continuous_im.comp_continuousOn hq)).div_const 2))
  rw [←intervalIntegral.integral_of_le hT,intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi,
    gap_zero,Angle.defect_zero,sub_zero]

end PhaseEnergy

end Kpz.ThermalPressure
