import Kpz.Profile.ScatterGaugeIntegrable
import Kpz.Profile.ScatterGaugeZone
import Kpz.Experiment.MomentInequalities

/-!
# Averaging a family of conditional variance estimates

The exceptional set of momenta may depend on the mark. Joint
measurability lets us commute the two almost-everywhere quantifiers
before applying the second-moment estimate on each momentum fibre.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open scoped ProbabilityTheory NNReal ComplexConjugate
namespace Kpz.Profile.Gauge.Shear
open Scatter Scatter.Cell Cut

variable {d n m : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {ε η N M T u x t k s B : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
  {C : Cutoff} {a : Fin (d-1)} {p : Place}

def reference : Measure Place :=
  volume.withDensity (fun p : Place => ENNReal.ofReal (slabTail 1 p))

lemma slab_nonneg (p : Place) : 0 ≤ slabTail 1 p :=
  mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) (tail_pos _).le

lemma slab_measurable : Measurable (slabTail 1) :=
  ((measurable_const.indicator measurableSet_Icc).comp measurable_fst).mul
    (measurable_tail.comp measurable_snd)

instance : IsFiniteMeasure reference :=
  isFiniteMeasure_withDensity ((lintegral_ofReal_ne_top_iff_integrable
    (slab_integrable 1).aestronglyMeasurable (.of_forall slab_nonneg)).mpr (slab_integrable 1))

lemma reference_zone : ∀ᵐ p ∂reference, p ∈ zone := by
  apply ae_iff.mpr
  have hm : MeasurableSet zone := measurable_fst measurableSet_Icc
  change reference zoneᶜ = 0
  rw [reference,withDensity_apply _ hm.compl]
  refine (setLIntegral_congr_fun hm.compl (g := fun _ => 0) ?_).trans (by simp)
  intro p hp
  change ENNReal.ofReal (slabTail 1 p) = 0
  rw [slabTail,indicator_of_notMem (show p.1 ∉ Icc (1/4:ℝ) 4 from hp),zero_mul,
    ENNReal.ofReal_zero]

lemma reference_integral (f : Place → ℝ) :
    (∫ p, f p ∂reference) = ∫ p, slabTail 1 p * f p := by
  rw [reference,integral_withDensity_eq_integral_toReal_smul slab_measurable.ennreal_ofReal
    (by simp)]
  simp only [ENNReal.toReal_ofReal (slab_nonneg _),smul_eq_mul]

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Y} [IsFiniteMeasure ν]

lemma im_integral_bound {f : X → ℂ} (hi : Integrable (fun p => ‖f p‖^2) μ) :
    (∫ p, (f p).im ∂μ)^2 ≤ μ.real univ * ∫ p, ‖f p‖^2 ∂μ := by
  by_cases h : Integrable (fun p => (f p).im) μ
  · have h₂ : Integrable (fun p => (f p).im^2) μ := by
      refine hi.mono' (by simp only [sq]; exact h.aestronglyMeasurable.mul h.aestronglyMeasurable) (.of_forall fun p => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _),←sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
    have hcs := Kpz.Experiment.integral_mul_sq_le μ (f := fun _ => 1)
      (g := fun p => (f p).im) (integrable_const _) h₂ (by simpa)
    simp only [one_mul,one_pow,integral_const,smul_eq_mul,mul_one] at hcs
    refine hcs.trans (mul_le_mul_of_nonneg_left (integral_mono h₂ hi fun p => ?_)
      measureReal_nonneg)
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
  rw [integral_undef h,zero_pow (by decide : 2 ≠ 0)]
  exact mul_nonneg measureReal_nonneg (integral_nonneg fun _ => sq_nonneg _)

lemma average_bound {f : X → Y → ℂ} (hm : Measurable (Function.uncurry f))
    (h : ∀ᵐ p ∂μ, Integrable (fun z => ‖f p z‖^2) ν ∧ (∫ z, ‖f p z‖^2 ∂ν) ≤ B) :
    (∫ z, (∫ p, (f p z).im ∂μ)^2 ∂ν) ≤ (μ.real univ)^2*B := by
  have h₁ := (hm.norm.pow_const 2).stronglyMeasurable
  have hi : Integrable (fun w : X × Y => ‖f w.1 w.2‖^2) (μ.prod ν) := by
    apply (integrable_prod_iff h₁.aestronglyMeasurable).mpr
    refine ⟨h.mono fun _ h => h.1,?_⟩
    simp only [Function.uncurry,Real.norm_of_nonneg (sq_nonneg _)]
    apply Integrable.of_bound h₁.integral_prod_right'.aestronglyMeasurable B
    filter_upwards [h] with p hp
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    exact hp.2
  have hil := hi.integral_prod_right
  have hir := hi.integral_prod_left
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (hil.const_mul (μ.real univ))
    (hi.prod_left_ae.mono fun z hz => im_integral_bound hz)).trans ?_
  rw [integral_const_mul,←integral_prod_symm _ hi,integral_prod _ hi,sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  exact (integral_mono_ae hir (integrable_const B) (h.mono fun _ h => h.2)).trans_eq
    (by rw [integral_const,smul_eq_mul])

end Kpz.Profile.Gauge.Shear
