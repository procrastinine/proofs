import Kpz.Profile.LimitRowCost

/-!
# From spectral coordinates to list costs

Realize the frequency, its two scaled approximants and the damping loss
on a conditional spectral probability space. The expectation of a product
of independent marked rows then gives the damped cost. All integrations
can be interchanged using only a size bound on a single row.
-/
noncomputable section
open Real Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ProbabilityTheory
namespace Kpz.Profile

open Kpz.Fibre Kpz.Setting Kpz.Rows Kpz.Transport Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
variable {κ : Kernel ℝ Ω} [IsMarkovKernel κ] {F : ℝ × Ω → X → ℂ}
variable {r : ℝ≥0} {ν : Measure X} [IsProbabilityMeasure ν]
variable {Z : ℝ × Ω → PhaseState} {N C ε x t : ℝ}

/-- Distribution of the four phase coordinates at fixed momentum. -/
def phaseLaw (κ : Kernel ℝ Ω) [IsMarkovKernel κ] (Z : ℝ × Ω → PhaseState) (k : ℝ) :
    ProbabilityMeasure PhaseState :=
  ProbabilityMeasure.map (⟨κ k, inferInstance⟩ : ProbabilityMeasure Ω) fun w => Z (k,w)

lemma phaseLaw_apply (κ : Kernel ℝ Ω) [IsMarkovKernel κ] (Z : ℝ × Ω → PhaseState) (k : ℝ) :
    (phaseLaw κ Z k : Measure PhaseState) = (κ k).map (fun w => Z (k,w)) := rfl

lemma dampedCost_phaseLaw (hZ : Measurable Z) (κ : Kernel ℝ Ω) [IsMarkovKernel κ]
    (x t k : ℝ) :
    dampedCost x t (phaseLaw κ Z k) =
      ∫ w, 1 - exp (-(Z (k,w)).2.2.2) * cos (x*(Z (k,w)).2.1 + t*(Z (k,w)).2.2.1) ∂κ k := by
  have hm : Measurable (fun w => Z (k,w)) := hZ.comp measurable_prodMk_left
  rw [dampedCost, phaseLaw_apply, integral_map hm.aemeasurable (by fun_prop)]

lemma dampedCost_measurable (hZ : Measurable Z) (κ : Kernel ℝ Ω) [IsMarkovKernel κ] (x t : ℝ) :
    Measurable fun k => dampedCost x t (phaseLaw κ Z k) := by
  simp_rw [dampedCost_phaseLaw hZ]
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_kernel_prod_right
  change StronglyMeasurable (fun p => 1 - exp (-(Z p).2.2.2) *
    cos (x*(Z p).2.1+t*(Z p).2.2.1))
  fun_prop

/-- At each point in the spectrum, both the loss and the imaginary
phase are determined by single-mark averages. -/
def PhaseCoordinates (r : ℝ≥0) (ν : Measure X) (κ : Kernel ℝ Ω) (F : ℝ × Ω → X → ℂ)
    (Z : ℝ × Ω → PhaseState) (x t : ℝ) : Prop :=
  Measurable Z ∧ ∀ᵐ p ∂brillouin ⊗ₘ κ,
    (Z p).2.2.2 = poissonLoss r ν (F p) ∧
    x*(Z p).2.1 + t*(Z p).2.2.1 = (r:ℝ) * (∫ u, F p u ∂ν).im

theorem PhaseCoordinates.nonneg (h : PhaseCoordinates r ν κ F Z x t) (hb : RowBound N C κ F) :
    ∀ᵐ k ∂brillouin, ∀ᵐ z ∂(phaseLaw κ Z k : Measure PhaseState), 0 ≤ z.2.2.2 := by
  filter_upwards [Measure.ae_ae_of_ae_compProd h.2] with k hk
  have hm : Measurable (fun w => Z (k,w)) := h.1.comp measurable_prodMk_left
  rw [phaseLaw_apply,ae_map_iff hm.aemeasurable
    (measurableSet_le measurable_const (by fun_prop))]
  filter_upwards [hk] with w hw
  rw [hw.1]
  exact poissonLoss_nonneg r ν (hb.unit _)

/-- The list cost and damped cost agree exactly at fixed N. -/
theorem PhaseCoordinates.quantum_mean (h : PhaseCoordinates r ν κ F Z x t)
    (hb : RowBound N C κ F) :
    (∫ s, quantumCost N κ F s ∂sampleLaw r ν) = dampedMean N x t (phaseLaw κ Z) := by
  have hi := hb.joint_integrable r ν
  unfold quantumCost dampedMean
  rw [integral_div]
  congr 1
  have he := (integral_prod _ hi).symm.trans (integral_prod_symm _ hi)
  refine he.trans ((Measure.integral_compProd hi.integral_prod_right).trans ?_)
  apply integral_congr_ae
  filter_upwards [Measure.ae_ae_of_ae_compProd h.2] with k hk
  rw [dampedCost_phaseLaw h.1, ← integral_div]
  apply integral_congr_ae
  filter_upwards [hk] with w hw
  have hF : Measurable (F (k,w)) := hb.measurable.comp measurable_prodMk_left
  change (∫ s, ‖1-sampleProduct (F (k,w)) s‖^2 / 2 / Dk k^2 ∂sampleLaw r ν) = _
  rw [integral_div, poisson_cost r ν hF (hb.unit _), hw.1, hw.2]

/-- Comparison with a Poisson average of the genuine product cost.
Each input concerns either one mark or a conditional frequency moment. -/
theorem PhaseCoordinates.physical_error (h : PhaseCoordinates r ν κ F Z x t)
    (hb : RowBound N C κ F) (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0)
    (hC : 0 < C) (hn : 1 ≤ N) (hε : 0 < ε) (hu : ε ≤ 1) (hlog : 1 ≤ log (2*N))
    {K : ℝ} (hK : 1 ≤ K) (hK' : K ≤ N^(1/10:ℝ))
    (hs : ∀ᵐ k ∂brillouin, |k| ≤ N^(-2+1/10:ℝ) →
      PhaseMoments q C N ε x t k (phaseLaw κ Z k)) :
    |phaseMean q N x t - ∫ s, quantumCost N κ F s ∂sampleLaw r ν| ≤
      21*(3 + 2*C)*(1+|x|+|t|)^2 * (K⁻¹ + K*ε*log (2*N)^7) := by
  rw [h.quantum_mean hb]
  exact phase_damped_error hd hH h0 htr hC hn hε hu hlog hK hK'
    (dampedCost_measurable h.1 _ x t).aemeasurable (h.nonneg hb) hs

end Kpz.Profile
