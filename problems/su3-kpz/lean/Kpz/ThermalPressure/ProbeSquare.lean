import Kpz.ThermalPressure.PhaseCharge
import Kpz.Experiment.MomentInequalities

/-!
# Second moment estimates for tested phase differences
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


/-- A second moment in the finite interval measure. The radius includes the
total mass of the interval. -/
structure SquareBound (μ : Measure Ω) (f : Ω → ℂ) (B : ℝ) : Prop where
  nonneg : 0 ≤ B
  measurable : Measurable f
  integrable : Integrable (fun w => ‖f w‖^2) μ
  budget : ∫ w, ‖f w‖^2 ∂μ ≤ B^2

namespace SquareBound

variable {f g : Ω → ℂ} {C : ℝ}

omit [IsFiniteMeasure μ] in
lemma mono (h : SquareBound μ f B) (hc : B ≤ C) : SquareBound μ f C :=
  ⟨h.nonneg.trans hc,h.measurable,h.integrable,
    h.budget.trans (pow_le_pow_left₀ h.nonneg hc _)⟩

omit [IsFiniteMeasure μ] in
lemma product (h : SquareBound μ f B) (k : SquareBound μ g C) :
    Integrable (fun w => ‖f w‖*‖g w‖) μ ∧ ∫ w, ‖f w‖*‖g w‖ ∂μ ≤ B*C := by
  have hi : Integrable (fun w => ‖f w‖*‖g w‖) μ := by
    apply (h.integrable.add k.integrable).mono'
      (h.measurable.norm.mul k.measurable.norm).aestronglyMeasurable
    refine .of_forall fun w => ?_
    rw [Pi.mul_apply,Real.norm_of_nonneg (by positivity)]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖f w‖-‖g w‖),norm_nonneg (f w),norm_nonneg (g w)]
  refine ⟨hi,le_of_sq_le_sq ?_ (mul_nonneg h.nonneg k.nonneg)⟩
  rw [mul_pow]
  exact (Experiment.integral_mul_sq_le μ (f:=fun w => ‖f w‖) (g:=fun w => ‖g w‖)
    h.integrable k.integrable hi).trans (mul_le_mul h.budget k.budget
      (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _))

omit [IsFiniteMeasure μ] in
lemma tested (h : SquareBound μ f B) (k : SquareBound μ g C)
    {v : Ω → ℝ} (Z : Jet.Test Ω) (hv : ∀ w, |v w| ≤ ‖f w‖*‖g w‖) :
    |∫ w, Z.z w * v w ∂μ| ≤ B*C := by
  obtain ⟨hi,he⟩ := h.product k
  rw [←Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi (.of_forall fun w => ?_)).trans he
  rw [Real.norm_eq_abs,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Z.bound w)).trans (hv w)

omit [IsFiniteMeasure μ] in
lemma add (h : SquareBound μ f B) (k : SquareBound μ g C) :
    SquareBound μ (fun w => f w + g w) (B+C) := by
  obtain ⟨hi,he⟩ := h.product k
  have hm := (h.measurable.add k.measurable).norm.pow_const 2
  have hu := (h.integrable.add (hi.const_mul 2)).add k.integrable
  have hh (w : Ω) : ‖f w + g w‖^2 ≤ ‖f w‖^2 + 2*(‖f w‖*‖g w‖) + ‖g w‖^2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans_eq (by ring)
  have hw : Integrable (fun w => ‖f w + g w‖^2) μ := hu.mono' hm.aestronglyMeasurable
    (.of_forall fun w => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hh w))
  refine ⟨add_nonneg h.nonneg k.nonneg,h.measurable.add k.measurable,hw,
    (integral_mono hw hu hh).trans ?_⟩
  have hu' : Integrable (fun w => ‖f w‖^2 + 2*(‖f w‖*‖g w‖)) μ :=
    h.integrable.add (hi.const_mul 2)
  simp only [Pi.add_apply]
  rw [integral_add hu' k.integrable,integral_add h.integrable (hi.const_mul 2),integral_const_mul]
  linarith [h.budget,k.budget]

end SquareBound

end Kpz.ThermalPressure
