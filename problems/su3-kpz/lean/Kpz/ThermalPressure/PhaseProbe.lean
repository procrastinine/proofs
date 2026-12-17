import Kpz.ThermalPressure.PhaseChord

/-!
# Testing the phase increment and replacing it by the product on two lines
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

lemma axis (h : PhaseEnergy μ F T B) (hT : 1/2 ≤ T) (Z : Jet.Test Ω)
    (hz : |z.im| ≤ T/2) :
    Integrable (fun w => Z.z w * (stripPhase (F w) z).re) μ ∧
    (testedLift μ Z F z).re = ∫ w, Z.z w * (stripPhase (F w) z).re ∂μ := by
  have hi := (h.moment hT hz).1
  have hw := (StripMean.tested_norm (F:=fun w => stripPhase (F w)) (z:=z) Z hi).1
  refine ⟨Z.integrable hi.re,?_⟩
  refine (integral_re hw).symm.trans (integral_congr_ae (.of_forall fun w => ?_))
  exact Complex.re_ofReal_mul _ _

lemma gap_mean (h : PhaseEnergy μ F T B) (hT : 1/2 ≤ T) (Z : Jet.Test Ω) (x : ℝ) :
    Integrable (fun w => Z.z w * gap (stripPhase (F w)) T x) μ ∧
    gap (testedLift μ Z F) T x = ∫ w, Z.z w * gap (stripPhase (F w)) T x ∂μ := by
  have hp : 0 ≤ T/2 := by linarith
  obtain ⟨h₁,e₁⟩ := h.axis hT Z (z:=edge x (-T/2))
    (by rw [edge_im,neg_div,abs_neg,abs_of_nonneg hp])
  obtain ⟨h₂,e₂⟩ := h.axis hT Z (z:=edge x (T/2)) (by rw [edge_im,abs_of_nonneg hp])
  obtain ⟨h₃,e₃⟩ := h.axis hT Z (z:=x) (by simpa using hp)
  simp only [gap,sides,Complex.add_re,mul_sub,mul_add,mul_left_comm (Z.z _) 2,e₁,e₂,e₃]
  refine ⟨(h₁.add h₂).sub (h₃.const_mul _),?_⟩
  rw [←integral_add h₁ h₂,←integral_const_mul]
  exact (integral_sub (h₁.add h₂) (h₃.const_mul 2)).symm

def paired (μ : Measure Ω) (Z : Jet.Test Ω) (F : Ω → ℂ → ℂ) (T x : ℝ) :=
  ∫ w, Z.z w * (conjugatePair (F w) T x).im ∂μ

lemma paired_error (h : PhaseEnergy μ F T B) (hT : 1/2 ≤ T)
    (Z : Jet.Test Ω) (hL : 1 ≤ L) (x : ℝ)
    (hk : ∀ t ∈ Ioc (0:ℝ) T, ∫ w, ‖conjugatePair (F w) t x - 1‖^2 ∂μ ≤ K) :
    |gap (testedLift μ Z F) T x - paired μ Z F T x| ≤
      8*((log L+2)*(K/2)+(2/L)*B) * (-log (1-T)) := by
  obtain ⟨hv,he⟩ := h.defect_bound (by linarith) hL x hk
  obtain ⟨hi,hi'⟩ := h.gap_mean hT Z x
  have hm : Integrable (fun w => Z.z w * (conjugatePair (F w) T x).im) μ := by
    have ha := hi.sub (Z.integrable hv)
    exact ha.congr (.of_forall fun w => by simp [mul_sub])
  rw [hi',paired,←integral_sub hi hm,←Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hv.abs (.of_forall fun w => ?_)).trans he
  rw [← mul_sub,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (Z.bound _)

lemma paired_bound (h : PhaseEnergy μ F T B) (hT : 1/2 ≤ T)
    (Z : Jet.Test Ω) (x : ℝ) : |paired μ Z F T x| ≤ μ.real univ := by
  have ht := (abs_of_nonneg (show 0 ≤ T by linarith)).trans_lt h.closed
  rw [←Real.norm_eq_abs,paired]
  refine (norm_integral_le_of_norm_le (integrable_const (1:ℝ))
    (.of_forall fun w => ?_)).trans_eq ?_
  · rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Z.bound _)).trans
      ((Complex.abs_im_le_norm _).trans_eq (paired_unit (h.phase w) x ht))
  rw [integral_const,smul_eq_mul,mul_one]

omit [IsFiniteMeasure μ] in
lemma pair_measurable (hf : Measurable (Function.uncurry F)) (t : ℝ) :
    Measurable (fun a : ℝ × Ω => conjugatePair (F a.2) t a.1) := by
  have hm : Measurable (fun a : ℝ × Ω => F a.2 a.1) :=
    hf.comp (measurable_snd.prodMk measurable_fst.complex_ofReal)
  have hi (y : ℝ) : Measurable (fun a : ℝ × Ω => F a.2 (edge a.1 y)) :=
    hf.comp (measurable_snd.prodMk (by fun_prop))
  exact ((Complex.continuous_conj.measurable.comp hm).pow_const 2).mul ((hi _).mul (hi _))

lemma paired_measurable (h : PhaseEnergy μ F T B) (Z : Jet.Test Ω) :
    Measurable (paired μ Z F T) :=
  ((Z.measurable.comp measurable_snd).mul
    (pair_measurable h.measurable T).im).stronglyMeasurable.integral_prod_right'.measurable

end PhaseEnergy

end Kpz.ThermalPressure
