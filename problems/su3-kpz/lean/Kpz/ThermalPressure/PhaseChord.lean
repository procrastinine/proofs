import Kpz.ThermalPressure.PhaseMean

/-!
# Pair multipliers and the nonlinear loss measured by their chord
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

def conjugatePair (f : ℂ → ℂ) (t x : ℝ) :=
  (conj (f x))^2 * (f (edge x (-t/2)) * f (edge x (t/2)))

variable {f : ℂ → ℂ}

lemma real_unit (h : PhasePath f) (x : ℝ) : ‖f x‖ = 1 := by
  rw [←h.exponential x (strip_real x),Complex.norm_exp,Complex.mul_re,h.real]
  simp

lemma paired_unit (h : PhasePath f) (x : ℝ) (ht : |t| < 1) :
    ‖conjugatePair f t x‖ = 1 := by
  have hh := congrArg norm (h.reflection (edge x (-t/2)) (lower ht))
  have he : conj (edge x (-t/2)) = edge x (t/2) := by
    apply Complex.ext <;> simp [neg_div]
  rw [he,norm_mul,RCLike.norm_conj,norm_one] at hh
  rw [conjugatePair,norm_mul,norm_pow,RCLike.norm_conj,real_unit h,one_pow,
    one_mul,norm_mul,hh]

lemma conjugatePair_eq (h : PhasePath f) (x : ℝ) (ht : |t| < 1) :
    conjugatePair f t x = unit (gap (stripPhase f) t x) := by
  let q := stripPhase f
  let w := q (edge x (-t/2)) + q (edge x (t/2)) - 2*q x
  have hx := h.reflection _ (strip_real x)
  rw [Complex.conj_ofReal] at hx
  have hv : conj (f x) = Complex.exp (-(Complex.I * q x)) := by
    rw [Complex.exp_neg,h.exponential x (strip_real x)]
    exact eq_inv_of_mul_eq_one_right hx
  have he : conjugatePair f t x = Complex.exp (Complex.I * w) := by
    rw [conjugatePair,hv,←h.exponential _ (lower ht),←h.exponential _ (upper ht),sq,
      ← Complex.exp_add,← Complex.exp_add,← Complex.exp_add]
    congr 1
    unfold w q
    ring
  have hn := paired_unit h x ht
  rw [he,Complex.norm_exp,exp_eq_one_iff,Complex.mul_re,Complex.I_re,Complex.I_im] at hn
  have hw : (gap (stripPhase f) t x:ℂ) = w := by
    apply Complex.ext
    · simp [gap,w,q,sides,Complex.mul_re]
    · rw [Complex.ofReal_im];linarith
  rw [he,Angle.unit,hw,mul_comm]

lemma defect_chord (h : PhasePath f) (x : ℝ) (ht : |t| < 1) :
    excess (stripPhase f) t x = ‖conjugatePair f t x - 1‖^2/2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_one,
    Complex.normSq_eq_norm_sq,paired_unit h x ht,map_one,mul_one,conjugatePair_eq h x ht,
    Angle.unit,Complex.exp_ofReal_mul_I_re,excess]
  ring

lemma paired_im (h : PhasePath f) (x : ℝ) (ht : |t| < 1) :
    (conjugatePair f t x).im = Real.sin (gap (stripPhase f) t x) := by
  rw [conjugatePair_eq h x ht,Angle.unit,Complex.exp_ofReal_mul_I_im]

theorem defect_bound (h : PhaseEnergy μ F T B) (hT : 0 ≤ T) (hL : 1 ≤ L) (x : ℝ)
    (hk : ∀ t ∈ Ioc (0:ℝ) T, ∫ w, ‖conjugatePair (F w) t x - 1‖^2 ∂μ ≤ K) :
    Integrable (fun w => gap (stripPhase (F w)) T x - (conjugatePair (F w) T x).im) μ ∧
    ∫ w, |gap (stripPhase (F w)) T x - (conjugatePair (F w) T x).im| ∂μ ≤
      8*((log L+2)*(K/2)+(2/L)*B) * (-log (1-T)) := by
  have ht := (abs_of_nonneg hT).trans_lt h.closed
  simp_rw [fun w => paired_im (h.phase w) x ht]
  refine h.deviation hT hL x ?_
  intro t ht
  have hh := (abs_of_pos ht.1).trans_lt (ht.2.trans_lt h.closed)
  simp_rw [fun w => defect_chord (h.phase w) x hh,integral_div]
  exact div_le_div_of_nonneg_right (hk t ht) (by norm_num)

end PhaseEnergy

end Kpz.ThermalPressure
