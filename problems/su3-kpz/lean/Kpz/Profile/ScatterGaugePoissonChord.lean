import Kpz.Profile.ScatterGaugePhaseControl

/-!
# Representing Poisson damping by a chord

A nonnegative loss E gives the exact squared chord
2(1−exp(−E)). This identifies the extra Poisson cost with a cut
variance and permits the same low-momentum comparison as for a
deterministic phase.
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

variable {A B T : ℝ} {f : ℝ × Ω → ℝ}

def lossAngle (r : ℝ≥0) (ν : Measure X) (F : ℝ × Ω → X → ℂ) (w : ℝ × Ω) :=
  arccos (exp (-poissonLoss r ν (F w)))

lemma lossAngle_measurable (r : ℝ≥0) (ν : Measure X) [SFinite ν] (hF : Measurable (Function.uncurry F)) :
    Measurable (lossAngle r ν F) := by
  have hi : Measurable (fun w => ∫ x, F w x ∂ν) :=
    hF.stronglyMeasurable.integral_prod_right'.measurable
  unfold lossAngle poissonLoss
  exact continuous_arccos.measurable.comp
    (Real.measurable_exp.comp (((measurable_const.sub hi.re).const_mul _).neg))

lemma lossAngle_cost (r : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν]
    (hu : ∀ w x, ‖F w x‖ = 1) (w : ℝ × Ω) :
    ‖signalPhase (lossAngle r ν F) w-1‖^2 = 2*(1-exp (-poissonLoss r ν (F w))) := by
  have h := poissonLoss_nonneg r ν (hu w)
  rw [signalPhase,Jet.chord_one_sq,lossAngle,Real.cos_arccos (by linarith [Real.exp_pos (-poissonLoss r ν (F w))]) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr h))]

theorem damping_estimate (hF : Measurable (Function.uncurry F))
    (hu : ∀ w x, ‖F w x‖ = 1)
    (hc : ∀ᵐ k ∂brillouin,
      Integrable (fun z => poissonLoss r ν (F (k,z))) (κ k) ∧
      (∫ z, poissonLoss r ν (F (k,z)) ∂κ k) ≤ A*N^4*Dk k^2)
    (ha : 0 ≤ A) (ht : 0 < T) (hn : 0 < N) :
    Integrable (cutDensity (signalPhase (lossAngle r ν F)) 1) (brillouin ⊗ₘ κ) ∧
      cutVariance N κ (signalPhase (lossAngle r ν F)) 1 ≤ 2*(2*A)*T+16/T := by
  have h₁ : Unimodular (Ω := Ω) 1 := ⟨measurable_const,fun _ => norm_one⟩
  apply cutError (signal_unimodular (lossAngle_measurable r ν hF)) h₁ ht hn (by positivity)
  filter_upwards [hc] with k hk _
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (hk.1.const_mul 2) (.of_forall fun z => ?_)).trans ?_
  · rw [Pi.one_apply,lossAngle_cost r ν hu]
    linarith only [Real.add_one_le_exp (-poissonLoss r ν (F (k,z)))]
  rw [integral_const_mul]
  linarith only [hk.2]

lemma list_pointwise (r : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν]
    (hF : Measurable (Function.uncurry F)) (hu : ∀ w x, ‖F w x‖ = 1)
    (hphase : ∀ w, (r:ℝ)*(∫ x, F w x ∂ν).im = f w) (g : ℝ × Ω → ℝ) (w : ℝ × Ω) :
    (∫ s, cutDensity (signalPhase g) (fun p => sampleProduct (F p) s) w ∂sampleLaw r ν) ≤
      cutDensity (signalPhase g) (signalPhase f) w +
      cutDensity (signalPhase (lossAngle r ν F)) 1 w := by
  have hm : Measurable (F w) := hF.comp measurable_prodMk_left
  have ht := exp_le_one_iff.mpr (neg_nonpos.mpr (poissonLoss_nonneg r ν (hu w)))
  unfold cutDensity
  rw [integral_div,Pi.one_apply,lossAngle_cost r ν hu,signalPhase,poisson_distance r ν hm (hu w),
    hphase,signalPhase,←Angle.chord,Jet.chord_one_sq,←add_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr (cos_le_one (g w-f w)))]

end Kpz.Profile.Gauge
