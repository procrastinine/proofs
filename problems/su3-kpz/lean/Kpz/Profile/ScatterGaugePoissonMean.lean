import Kpz.Profile.ScatterGaugePoissonChord

/-!
# From a phase approximation to sampled lists

The expected squared error over the Poisson samples is bounded by the
undamped phase error plus a separate chord involving the real loss.
Both the integrability and the error bound are obtained before taking
any limit.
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

variable {A B T : ℝ} {f g : ℝ × Ω → ℝ}

def sampleCost (κ : Kernel ℝ Ω) (N : ℝ) (F : ℝ × Ω → X → ℂ) (g : ℝ × Ω → ℝ) (s : Sample X) :=
  cutVariance N κ (signalPhase g) (fun p => sampleProduct (F p) s)

theorem sample_estimate (hF : Measurable (Function.uncurry F))
    (hu : ∀ w x, ‖F w x‖ = 1)
    (hc : ∀ᵐ k ∂brillouin,
      Integrable (fun z => poissonLoss r ν (F (k,z))) (κ k) ∧
      (∫ z, poissonLoss r ν (F (k,z)) ∂κ k) ≤ A*N^4*Dk k^2)
    (ha : 0 ≤ A) (ht : 0 < T) (hn : 0 < N)
    (hphase : ∀ w, (r:ℝ)*(∫ x, F w x ∂ν).im = f w)
    (hg : PhaseEstimate κ N f g B) :
    (∀ᵐ s ∂sampleLaw r ν, Integrable
      (cutDensity (signalPhase g) (fun p => sampleProduct (F p) s)) (brillouin ⊗ₘ κ)) ∧
    Integrable (sampleCost κ N F g) (sampleLaw r ν) ∧
    (∫ s, sampleCost κ N F g s ∂sampleLaw r ν) ≤ B+(2*(2*A)*T+16/T) := by
  let G := fun s => cutDensity (signalPhase g) (fun p => sampleProduct (F p) s)
  have hm : Measurable (Function.uncurry G) :=
    ((((signal_unimodular hg.second).measurable.comp measurable_snd).sub
      (joint_sampleProduct hF)).norm.pow_const 2).div
      ((Dk_continuous.measurable.comp (measurable_fst.comp measurable_snd)).pow_const 2)
  have hi (w : ℝ × Ω) : Integrable (fun s => G s w) (sampleLaw r ν) := by
    refine Integrable.of_bound (hm.comp (measurable_prodMk_right (y := w))).aestronglyMeasurable
      (4/Dk w.1^2) (.of_forall fun s => ?_)
    change ‖cutDensity (signalPhase g) (fun p => sampleProduct (F p) s) w‖ ≤ _
    rw [Real.norm_of_nonneg (cutDensity_nonneg _ _ _),cutDensity]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have hb := norm_sub_le (signalPhase g w) (sampleProduct (F w) s)
    rw [(signal_unimodular hg.second).unit,norm_sampleProduct (hu w)] at hb
    exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq (by norm_num)
  have h := damping_estimate hF hu hc ha ht hn
  obtain ⟨h₁,h₂,h₃⟩ := Angle.integral_bound_prod (μ := sampleLaw r ν) hm
    (fun _ _ => cutDensity_nonneg _ _ _)
    (.of_forall fun w => ⟨hi w,list_pointwise r ν hF hu hphase g w⟩)
    (hg.symm.integrable.add h.1)
  refine ⟨h₁.prod_right_ae,h₂.div_const _,?_⟩
  unfold sampleCost cutVariance
  rw [integral_div]
  refine (div_le_div_of_nonneg_right h₃ (sq_nonneg _)).trans ?_
  have hj : Integrable (cutDensity (signalPhase g) (signalPhase f)) (brillouin ⊗ₘ κ) := hg.symm.integrable
  rw [integral_add hj h.1,add_div]
  exact add_le_add hg.symm.bound h.2

end Kpz.Profile.Gauge
