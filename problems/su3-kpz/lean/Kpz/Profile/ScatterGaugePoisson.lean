import Kpz.Profile.ScatterGaugeEvolution

/-!
# Squared error of a signed Poisson product

The same relative cost gives the exact mean square for a sampled
product. In particular it controls expected list errors before any
averaging over spectral parameters.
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

theorem poisson_distance (r : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν]
    {f : X → ℂ} (hf : Measurable f) (hu : ∀ x, ‖f x‖ = 1) (a : ℝ) :
    (∫ s, ‖Angle.unit a - sampleProduct f s‖^2 ∂sampleLaw r ν) =
      2*(1-exp (-poissonLoss r ν f)*cos (a - (r:ℝ)*(∫ x, f x ∂ν).im)) := by
  let g := fun s => Angle.unit (-a) * sampleProduct f s
  have hg : Integrable g (sampleLaw r ν) :=
    (integrable_const (1:ℝ)).mono'
      (measurable_const.mul (measurable_sampleProduct hf)).aestronglyMeasurable
      (.of_forall fun s => by simp [g,norm_sampleProduct hu])
  have he (s : Sample X) : ‖Angle.unit a-sampleProduct f s‖^2 = 2*(1-(g s).re) := by
    have hu' : 1 - g s = Angle.unit (-a)*(Angle.unit a-sampleProduct f s) := by
      rw [mul_sub,← Angle.unit_add,neg_add_cancel,Angle.unit_zero]
    have hn : ‖1 - g s‖ = ‖Angle.unit a - sampleProduct f s‖ := by
      rw [hu',norm_mul,Angle.norm_unit,one_mul]
    rw [←hn,Complex.sq_norm,Complex.normSq_sub,Complex.normSq_one,Complex.normSq_eq_norm_sq,
      one_mul,Complex.conj_re,show ‖g s‖ = 1 by simp [g,norm_sampleProduct hu]]
    ring
  have hi : Integrable (fun s => (g s).re) (sampleLaw r ν) := hg.re
  have he' : (∫ s, (g s).re ∂sampleLaw r ν) = (∫ s, g s ∂sampleLaw r ν).re := integral_re hg
  simp_rw [he]
  rw [integral_const_mul,integral_sub (integrable_const _) hi,integral_const,probReal_univ,
    one_smul,he']
  unfold g
  rw [integral_const_mul,poisson_product r ν hf hu,Angle.unit,←Complex.exp_add,Complex.exp_re]
  let w := ∫ x, f x ∂ν
  have hre : ((((-a:ℝ):ℂ)*Complex.I)+(r:ℂ)*(w-1)).re = -poissonLoss r ν f := by
    simp [w,poissonLoss,Complex.mul_re]
    ring
  have him : ((((-a:ℝ):ℂ)*Complex.I)+(r:ℂ)*(w-1)).im = -(a-(r:ℝ)*w.im) := by
    simp [Complex.mul_im]
    ring
  rw [hre,him,cos_neg]

def listError (Z : ℝ × Ω → PhaseState) (N x t : ℝ) (F : ℝ × Ω → X → ℂ)
    (s : Sample X) (p : ℝ × Ω) :=
  cutDensity (evolution Z N x t) (fun p => sampleProduct (F p) s) p

lemma listError_measurable (hZ : Measurable Z) (hF : Measurable (Function.uncurry F))
    (N x t : ℝ) : Measurable (Function.uncurry (listError Z N x t F)) := by
  exact ((((evolution_ok hZ N x t).measurable.comp measurable_snd).sub
    (joint_sampleProduct hF)).norm.pow_const 2).div
    ((Dk_continuous.measurable.comp (measurable_fst.comp measurable_snd)).pow_const 2)

lemma listError_integrable (r : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν]
    (hF : Measurable (Function.uncurry F)) (hu : ∀ p j, ‖F p j‖ = 1)
    (Z : ℝ × Ω → PhaseState) (N x t : ℝ) (p : ℝ × Ω) :
    Integrable (fun s => listError Z N x t F s p) (sampleLaw r ν) := by
  have hm : Measurable (F p) := hF.comp measurable_prodMk_left
  have hi : Integrable
      (fun s => ‖evolution Z N x t p - sampleProduct (F p) s‖^2) (sampleLaw r ν) := by
    refine Integrable.of_bound ((measurable_const.sub
      (measurable_sampleProduct hm)).norm.pow_const 2).aestronglyMeasurable 4
        (.of_forall fun s => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h : ‖evolution Z N x t p - sampleProduct (F p) s‖ ≤ 2 :=
      (norm_sub_le _ _).trans_eq (by rw [norm_sampleProduct (hu p),evolution,Angle.norm_unit];norm_num)
    nlinarith [norm_nonneg (evolution Z N x t p - sampleProduct (F p) s)]
  exact hi.div_const _

lemma expected_listError (h : PhaseCoordinates r ν κ F Z x t)
    (hm : Measurable (Function.uncurry F)) (hu : ∀ p j, ‖F p j‖ = 1) (N : ℝ) :
    ∀ᵐ p ∂brillouin ⊗ₘ κ, (∫ s, listError Z N x t F s p ∂sampleLaw r ν) =
      2*relativeCost Z N x t p := by
  filter_upwards [h.2] with p hp
  unfold listError cutDensity relativeCost errorAngle evolution bandAngle
  have hf : Measurable (F p) := hm.comp measurable_prodMk_left
  rw [integral_div,poisson_distance r ν hf (hu p),hp.1,hp.2,mul_div_assoc]

end Kpz.Profile.Gauge
