import Kpz.Profile.ScatterGaugeVariogram
import Kpz.Profile.LimitZones

/-!
# Comparing two rows in cut variance

A quadratic estimate at small momentum suffices for a global bound
on the cut. The remaining momenta cost just the inverse of the cutoff
in macroscopic units.
-/
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum Kpz.LaxFamily
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Gauge
open Scatter Cut Real

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
  {N T A : ℝ} {F G : ℝ × Ω → ℂ}

def fibreError (κ : Kernel ℝ Ω) (F G : ℝ × Ω → ℂ) (p : ℝ) :=
  ∫ z, ‖F (p,z) - G (p,z)‖^2 ∂κ p

structure Unimodular (F : ℝ × Ω → ℂ) : Prop where
  measurable : Measurable F
  unit : ∀ z, ‖F z‖ = 1

lemma fibreError_nonneg (κ : Kernel ℝ Ω) (F G : ℝ × Ω → ℂ) (p : ℝ) :
    0 ≤ fibreError κ F G p := integral_nonneg fun _ => sq_nonneg _

variable (hF : Unimodular F) (hG : Unimodular G)
include hF hG

lemma fibreError_bound (κ : Kernel ℝ Ω) [IsMarkovKernel κ] (p : ℝ) : fibreError κ F G p ≤ 4 := by
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (integrable_const (4:ℝ)) (.of_forall fun z => ?_)).trans_eq (by simp)
  nlinarith [norm_nonneg (F (p,z) - G (p,z)),norm_sub_le (F (p,z)) (G (p,z)),
    hF.unit (p,z),hG.unit (p,z)]

lemma fibreError_measurable (κ : Kernel ℝ Ω) [IsMarkovKernel κ] : Measurable (fibreError κ F G) :=
  (StronglyMeasurable.integral_kernel_prod_right
    (((hF.measurable.sub hG.measurable).norm.pow_const 2).stronglyMeasurable)).measurable

lemma fibreError_integrable (κ : Kernel ℝ Ω) [IsMarkovKernel κ] (p : ℝ) :
    Integrable (fun z => ‖F (p,z) - G (p,z)‖^2) (κ p) := by
  refine Integrable.of_bound (((hF.measurable.sub hG.measurable).norm.pow_const 2).comp
    measurable_prodMk_left).aestronglyMeasurable 4 (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [norm_nonneg (F (p,z) - G (p,z)),norm_sub_le (F (p,z)) (G (p,z)),
    hF.unit (p,z),hG.unit (p,z)]

theorem cutError (hr : 0 < T) (hn : 0 < N) (ha : 0 ≤ A)
    (h : ∀ᵐ p ∂brillouin, |p| ≤ T/N^2 →
      fibreError κ F G p ≤ A*N^4*Dk p^2) :
    Integrable (cutDensity F G) (brillouin ⊗ₘ κ) ∧
      cutVariance N κ F G ≤ 2*A*T + 16/T := by
  let r := T/N^2
  have hp : 0 < r := by unfold r;positivity
  have he (p : ℝ) : ∫ z, cutDensity F G (p,z) ∂κ p = fibreError κ F G p / Dk p^2 := by
    unfold cutDensity fibreError
    simp only [integral_div]
  have hi : Integrable (fun p => 0 / Dk p^2) brillouin := by simp
  obtain ⟨hi',hc⟩ := phase_zone_error hp hp (show 0 ≤ A*N^4 by positivity)
    (show 0 ≤ A*N^4 by positivity) le_rfl hi
    (fibreError_measurable hF hG κ).aemeasurable (by
      filter_upwards [h] with p hp'
      rw [zero_sub,abs_neg,abs_of_nonneg (fibreError_nonneg κ F G p)]
      exact ⟨fibreError_bound hF hG κ p,fun hpp => ⟨by simpa using hp' hpp,hp' hpp⟩⟩)
  have hm : Measurable (cutDensity F G) :=
    ((hF.measurable.sub hG.measurable).norm.pow_const 2).div
      ((Dk_continuous.measurable.comp measurable_fst).pow_const 2)
  have hil : Integrable (cutDensity F G) (brillouin ⊗ₘ κ) := by
    refine (Measure.integrable_compProd_iff hm.aestronglyMeasurable).mpr
      ⟨.of_forall fun p => (fibreError_integrable hF hG κ p).div_const (Dk p^2),?_⟩
    have hz (p : ℝ × Ω) : ‖cutDensity F G p‖ = cutDensity F G p :=
      Real.norm_of_nonneg (by unfold cutDensity; positivity)
    simp_rw [hz,he]
    exact hi'
  refine ⟨hil,?_⟩
  rw [cutVariance,Measure.integral_compProd hil,div_le_iff₀ (by positivity)]
  simp_rw [he]
  simp only [zero_div,integral_zero,zero_sub,abs_neg,mul_zero,add_zero] at hc
  refine (le_abs_self _).trans (hc.trans_eq ?_)
  unfold r
  field_simp
  ring

end Kpz.Profile.Gauge
