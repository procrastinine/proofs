module

public import Mbl.Transport.Transport
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The current spectral measure and its regularized response

Multiplication by ω² converts a density measure to the measure
of its time derivative. We identify the regularized response of
the latter with the real part of a one-sided Laplace transform.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace Mbl.Transport

open Mbl.LateTime

def currentLaw (μ : Measure ℝ) := μ.withDensity (fun ω => ENNReal.ofReal (ω^2))

lemma currentLaw_finite {μ : Measure ℝ} (h : Integrable (fun ω => ω^2) μ) :
    IsFiniteMeasure (currentLaw μ) :=
  isFiniteMeasure_withDensity_ofReal h.hasFiniteIntegral

lemma currentLaw_integral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ : Measure ℝ) (F : ℝ → V) :
    (∫ ω, F ω ∂currentLaw μ) = ∫ ω, (ω^2) • F ω ∂μ := by
  rw [currentLaw, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp_rw [ENNReal.toReal_ofReal (sq_nonneg _)]

theorem currentLaw_window (μ : Measure ℝ) (v : ℝ) :
    (currentLaw μ).real (Set.Icc (-v) v) = currentMass μ v := by
  rw [currentLaw, measureReal_def, withDensity_apply _ measurableSet_Icc, currentMass]
  exact (integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall (fun ω => sq_nonneg ω))
    (continuous_id.pow 2).aestronglyMeasurable).symm

theorem response_eq (μ : Measure ℝ) (η : ℝ) :
    response μ η = ∫ ω, η / (η^2 + ω^2) ∂currentLaw μ := by
  rw [currentLaw_integral]
  simp only [response, currentKernel, smul_eq_mul, mul_comm]

lemma charFun_phase (μ : Measure ℝ) (t : ℝ) :
    charFun μ t = ∫ ω, phase ω t ∂μ := by
  simp only [charFun_apply_real, phase, Complex.ofReal_mul]

lemma phase_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    Integrable (fun ω => phase ω t) μ :=
  (integrable_const (1:ℝ)).mono' (by unfold phase; fun_prop)
    (Eventually.of_forall (fun _ => (norm_phase _ _).le))

lemma charFun_real (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    (charFun μ t).re = ∫ ω, (phase ω t).re ∂μ := by
  rw [charFun_phase]
  exact (Complex.reCLM.integral_comp_comm (phase_integrable μ t)).symm

variable {η : ℝ}

lemma laplace_phase (hη : 0 < η) (ω : ℝ) :
    (∫ t in Set.Ioi (0:ℝ), Real.exp (-η*t) * (phase ω t).re) = η / (η^2 + ω^2) := by
  let z : ℂ := -(η:ℂ) + (ω:ℂ)*Complex.I
  have hr : z.re = -η := by simp [z]
  have hi : z.im = ω := by simp [z]
  have hz : z.re < 0 := hr ▸ neg_lt_zero.mpr hη
  have he (t : ℝ) :
      Real.exp (-η*t) * (phase ω t).re = Complex.reCLM (Complex.exp (z*t)) := by
    have hm : z*t = ((-η*t : ℝ) : ℂ) + ((t*ω : ℝ) : ℂ) * Complex.I := by
      unfold z
      push_cast
      ring
    rw [hm, Complex.exp_add, ← Complex.ofReal_exp, Complex.reCLM_apply,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rfl
  simp_rw [he]
  rw [Complex.reCLM.integral_comp_comm (integrableOn_exp_mul_complex_Ioi hz 0),
    integral_exp_mul_complex_Ioi hz, Complex.reCLM_apply, Complex.ofReal_zero,
    mul_zero, Complex.exp_zero, Complex.div_re, Complex.normSq_apply, hr, hi]
  simp only [Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.one_im]
  ring

lemma laplace_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (hη : 0 < η) :
    Integrable (fun p : ℝ × ℝ => Real.exp (-η*p.1) * (phase p.2 p.1).re)
      ((volume.restrict (Set.Ioi 0)).prod μ) := by
  have hi : Integrable (fun t : ℝ => Real.exp (-η*t)) (volume.restrict (Set.Ioi 0)) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hη) 0
  refine (hi.comp_fst μ).mono' (by unfold phase; fun_prop) (Eventually.of_forall ?_)
  intro x
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (Real.exp_pos _).le
    ((Complex.abs_re_le_norm _).trans_eq (norm_phase _ _))

theorem laplace_transform (μ : Measure ℝ) [IsFiniteMeasure μ] (hη : 0 < η) :
    (∫ t in Set.Ioi (0:ℝ), Real.exp (-η*t) * (charFun μ t).re) =
      ∫ ω, η / (η^2 + ω^2) ∂μ := by
  simp_rw [charFun_real μ, ← integral_const_mul]
  rw [integral_integral_swap (f := fun t ω => Real.exp (-η*t) * (phase ω t).re)
    (laplace_integrable μ hη)]
  simp_rw [laplace_phase hη]

theorem response_laplace (μ : Measure ℝ) [IsFiniteMeasure (currentLaw μ)] (hη : 0 < η) :
    response μ η = ∫ t in Set.Ioi (0:ℝ), Real.exp (-η*t) * (charFun (currentLaw μ) t).re := by
  rw [response_eq, laplace_transform _ hη]

end Mbl.Transport
