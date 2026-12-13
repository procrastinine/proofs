import Kpz.Profile.ScatterGaugePoisson
import Kpz.Profile.WaveAngleMean

/-!
# Vector error before averaging over lists

The squared error of a random list, integrated over the full singular
charge measure, has a finite expectation. Averaging the product before
taking the squared norm gives the same upper bound.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open scoped ProbabilityTheory NNReal ComplexConjugate
namespace Kpz.Profile.Gauge
open Scatter Cut

variable {d n : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {ε η N C x t k K : ℝ}
  {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {ν : Measure X} [IsProbabilityMeasure ν] {r : ℝ≥0}
  {κ : Kernel ℝ Ω} [IsMarkovKernel κ] {F : ℝ × Ω → X → ℂ}
  {Z : ℝ × Ω → PhaseState} {μ : Measure PhaseState} [IsProbabilityMeasure μ]

variable {B : ℝ} (h : Approximation κ Z N x t B)
  (hc : PhaseCoordinates r ν κ F Z x t)
  (hm : Measurable (Function.uncurry F)) (hu : ∀ p j, ‖F p j‖ = 1)

include h hc hm hu in
theorem Approximation.sampled :
    let E := fun s => cutVariance N κ (evolution Z N x t) (fun p => sampleProduct (F p) s)
    Integrable (Function.uncurry (listError Z N x t F))
      ((sampleLaw r ν).prod (brillouin ⊗ₘ κ)) ∧
    Integrable E (sampleLaw r ν) ∧ (∫ s, E s ∂sampleLaw r ν) ≤ 2*B := by
  intro E
  obtain ⟨hi,hE,hb⟩ := Angle.integral_bound_prod (μ := sampleLaw r ν)
    (listError_measurable h.measurable hm N x t)
    (fun _ _ => cutDensity_nonneg _ _ _)
    ((expected_listError hc hm hu N).mono fun p hp =>
      ⟨listError_integrable r ν hm hu Z N x t p,hp.le⟩) (h.integrable.const_mul 2)
  refine ⟨hi,hE.div_const _,?_⟩
  unfold E cutVariance
  rw [integral_div]
  refine (div_le_div_of_nonneg_right hb (sq_nonneg _)).trans ?_
  rw [integral_const_mul,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h.small (by norm_num)

lemma average_distance {g : X → ℂ} (hg : Measurable g) (h₁ : ∀ z, ‖g z‖ = 1)
    (ν : Measure X) [IsProbabilityMeasure ν] (a : ℂ) :
    ‖a - (∫ z, g z ∂ν)‖^2 ≤ ∫ z, ‖a-g z‖^2 ∂ν := by
  have hi : Integrable g ν := (integrable_const (1:ℝ)).mono' hg.aestronglyMeasurable
    (.of_forall fun z => (h₁ z).le)
  have hb : ‖∫ z, g z ∂ν‖ ≤ 1 :=
    (norm_integral_le_of_norm_le (integrable_const (1:ℝ))
      (.of_forall fun z => (h₁ z).le)).trans_eq (by simp)
  let f := fun z => g z * conj a
  have he (z) : ‖a - g z‖^2 = Complex.normSq a + 1 - 2*(f z).re := by
    rw [norm_sub_rev,Complex.sq_norm,Complex.normSq_sub,Complex.normSq_eq_norm_sq (g z),h₁]
    unfold f
    ring
  have hf : Integrable f ν := hi.mul_const _
  have hr : Integrable (fun z => (f z).re) ν := hf.re
  have h' : (∫ z, (f z).re ∂ν) = (∫ z, f z ∂ν).re := integral_re hf
  simp_rw [he]
  rw [integral_sub (integrable_const _) (hr.const_mul 2),integral_const,probReal_univ,one_smul,
    integral_const_mul,h']
  unfold f
  rw [integral_mul_const,norm_sub_rev,Complex.sq_norm,Complex.normSq_sub,Complex.normSq_eq_norm_sq]
  nlinarith only [hb,norm_nonneg (∫ z, g z ∂ν)]

def meanProduct (r : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν]
    (F : ℝ × Ω → X → ℂ) (p : ℝ × Ω) :=
  ∫ s, sampleProduct (F p) s ∂sampleLaw r ν

include h hc hm hu in
theorem Approximation.averaged :
    Integrable (cutDensity (evolution Z N x t) (meanProduct r ν F)) (brillouin ⊗ₘ κ) ∧
    cutVariance N κ (evolution Z N x t) (meanProduct r ν F) ≤ 2*B := by
  have hg : Measurable (meanProduct r ν F) :=
    (joint_sampleProduct hm).stronglyMeasurable.integral_prod_left'.measurable
  have hi := cutDensity_measurable (evolution_ok h.measurable N x t).measurable hg
  have he : ∀ᵐ p ∂brillouin ⊗ₘ κ,
      cutDensity (evolution Z N x t) (meanProduct r ν F) p ≤ 2*relativeCost Z N x t p := by
    filter_upwards [expected_listError hc hm hu N] with p hp
    rw [←hp]
    unfold listError cutDensity meanProduct
    rw [integral_div]
    have hf : Measurable (F p) := hm.comp measurable_prodMk_left
    exact div_le_div_of_nonneg_right
      (average_distance (measurable_sampleProduct hf) (norm_sampleProduct (hu p)) _ _)
      (sq_nonneg _)
  refine ⟨(h.integrable.const_mul 2).mono' hi.aestronglyMeasurable ?_,?_⟩
  · filter_upwards [he] with p hp
    rw [Real.norm_of_nonneg (cutDensity_nonneg _ _ _)]
    exact hp
  refine (div_le_div_of_nonneg_right (integral_mono_of_nonneg
    (.of_forall (cutDensity_nonneg _ _)) (h.integrable.const_mul 2) he) (sq_nonneg _)).trans ?_
  rw [integral_const_mul,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h.small (by norm_num)

end Kpz.Profile.Gauge
