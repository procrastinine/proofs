module

public import Kpz.Profile.WaveProjectionSumStep
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
public import Mathlib.MeasureTheory.Function.SimpleFuncDense
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Integrability of the trace potential

Bounds in the matrix order give a common integrable majorant
for every pair of measurable inputs in the two order intervals.
The second interval starts at the identity, where the matrix
logarithm is continuous.
-/

@[expose] public section

noncomputable section

open Matrix NormedSpace
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Square.ProjectionSum

variable {n : ℕ}

open MeasureTheory Set

lemma continuous_traceExp : Continuous (traceExp (n:=n)) := by
  let +nondep : NormedAlgebra ℚ (Operator n) := .restrictScalars ℚ ℂ _
  exact Complex.continuous_re.comp (exp_continuous.matrix_trace)

lemma continuous_log : ContinuousOn (CFC.log : Operator n → Operator n) (Ici 1) :=
  CFC.continuousOn_log.mono fun _ h =>
    ⟨(positive_of_one_le h).isHermitian.isSelfAdjoint,(positive_of_one_le h).isUnit⟩

lemma continuous_potential (A : Operator n) : ContinuousOn (potential A) (Ici 1) :=
  continuous_traceExp.comp_continuousOn (continuousOn_const.add continuous_log)

lemma continuous_past (B : Operator n) : Continuous (fun A => potential A B) :=
  continuous_traceExp.comp (continuous_id.add continuous_const)

lemma norm_potential_le {A B P Q : Operator n} (ha : A ∈ Icc 0 P) (hb : B ∈ Icc 1 Q) :
    ‖potential A B‖ ≤ potential P Q := by
  have h := tilted_hermitian ha.1.posSemidef.isHermitian B
  rw [potential,Real.norm_of_nonneg (traceExp_nonneg h)]
  exact traceExp_mono h (add_le_add ha.2
    (CFC.log_le_log hb.2 (positive_of_one_le hb.1).isStrictlyPositive))

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {A B : Ω → Operator n} {P Q : Operator n}

lemma measurable_potential (hA : AEStronglyMeasurable A μ) (hB : AEStronglyMeasurable B μ)
    (hb : ∀ᵐ w ∂μ, 1 ≤ B w) :
    AEStronglyMeasurable (fun w => potential (A w) (B w)) μ := by
  classical
  let : MeasurableSpace (Operator n) := borel _
  have : BorelSpace (Operator n) := ⟨rfl⟩
  have hlog : AEStronglyMeasurable (fun w => CFC.log (B w)) μ := by
    have h := continuous_log (n:=n) |>.measurable_piecewise
      continuous_zero.continuousOn isClosed_Ici.measurableSet
    apply (h.comp_aemeasurable hB.aemeasurable).aestronglyMeasurable.congr
    filter_upwards [hb] with w hw
    exact Set.piecewise_eq_of_mem _ _ _ hw
  exact continuous_traceExp.comp_aestronglyMeasurable (hA.add hlog)

variable [IsFiniteMeasure μ]

lemma integrable_input (hB : AEStronglyMeasurable B μ)
    (hb : ∀ᵐ w ∂μ, B w ∈ Icc 1 Q) : Integrable B μ := by
  apply (integrable_const ‖Q‖).mono' hB
  filter_upwards [hb] with w hw
  exact CStarAlgebra.norm_le_norm_of_le_of_nonneg hw.2 (zero_le_one.trans hw.1)

lemma integrable_potential (hA : AEStronglyMeasurable A μ) (hB : AEStronglyMeasurable B μ)
    (ha : ∀ᵐ w ∂μ, A w ∈ Icc 0 P) (hb : ∀ᵐ w ∂μ, B w ∈ Icc 1 Q) :
    Integrable (fun w => potential (A w) (B w)) μ := by
  apply (integrable_const (potential P Q)).mono'
    (measurable_potential hA hB (hb.mono fun _ h => h.1))
  filter_upwards [ha,hb] with w hw hw'
  exact norm_potential_le hw hw'

end Kpz.Profile.UniformColour.Certificate.Square.ProjectionSum
