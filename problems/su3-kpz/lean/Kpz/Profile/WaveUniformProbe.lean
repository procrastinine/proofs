import Kpz.Profile.WaveUniformAdjoint
import Kpz.Profile.WaveUniformCurrent

/-!
# Recovering a matrix variance from a single probe

A traceless random Hermitian matrix with conjugation-invariant law
has the same variance in every normalized traceless direction. Its
total variance is obtained by summing the covariance operator over
matrix units.
-/

noncomputable section

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Angular

variable {n : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {B : X → SquareMatrix n}

namespace Probe

omit [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] in
private lemma continuous (hb : Continuous B) (Q : SquareMatrix n) :
    Continuous (fun x => trace (Q * B x) • B x) :=
  (continuous_const.matrix_mul hb).matrix_trace.smul hb

def operator (μ : Measure X) [IsFiniteMeasure μ] (hb : Continuous B) :
    SquareMatrix n →ₗ[ℂ] SquareMatrix n where
  toFun Q := ∫ x, trace (Q * B x) • B x ∂μ
  map_add' Q R := by
    simp only [Matrix.add_mul,trace_add,add_smul]
    exact integral_add (Coherent.integrable_cont (continuous hb Q))
      (Coherent.integrable_cont (continuous hb R))
  map_smul' c Q := by
    simp only [RingHom.id_apply,Matrix.smul_mul,trace_smul,smul_eq_mul,mul_smul]
    exact integral_smul _ _

def Invariant (μ : Measure X) (B : X → SquareMatrix n) : Prop :=
  ∀ U : SquareMatrix n, Uᴴ * U = 1 → ∃ T : X → X,
    MeasurePreserving T μ μ ∧ ∀ x, B (T x) = U * B x * Uᴴ

lemma rotate (hb : Continuous B) (h : Invariant μ B) :
    AdjointInvariant (operator μ hb) := by
  intro U hu Q
  obtain ⟨T,ht,he⟩ := h _ hu
  have hm := integral_map (μ := μ) ht.measurable.aemeasurable
    (continuous hb (U * Q * Uᴴ)).aestronglyMeasurable
  rw [ht.map_eq] at hm
  let G := (LinearMap.mulRight ℂ Uᴴ).comp (LinearMap.mulLeft ℂ U)
  have hg := (LinearMap.toContinuousLinearMap G).integral_comp_comm
    (Coherent.integrable_cont (ν := μ) (continuous hb Q))
  change (∫ x, U * (trace (Q * B x) • B x) * Uᴴ ∂μ) =
    U * (operator μ hb Q) * Uᴴ at hg
  rw [← hg]
  refine hm.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
  dsimp only
  rw [he,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (U * Q),hu,
    Matrix.mul_one,trace_mul_cycle,← Matrix.mul_assoc,hu,Matrix.one_mul,
    Matrix.mul_smul,Matrix.smul_mul]

lemma coefficient (hb : Continuous B) (Q : SquareMatrix n) :
    trace (Q * operator μ hb Q) = ∫ x, trace (Q * B x)^2 ∂μ := by
  let G := (Matrix.traceLinearMap (Fin n) ℂ ℂ).comp (LinearMap.mulLeft ℂ Q)
  have hg := (LinearMap.toContinuousLinearMap G).integral_comp_comm
    (Coherent.integrable_cont (ν := μ) (continuous hb Q))
  change (∫ x, trace (Q * (trace (Q * B x) • B x)) ∂μ) =
    trace (Q * operator μ hb Q) at hg
  simp only [Matrix.mul_smul,trace_smul,smul_eq_mul,← sq] at hg
  exact hg.symm

lemma matrix_units (hb : Continuous B) :
    ∑ i, ∑ j, operator μ hb (single i j 1) i j = ∫ x, trace (B x * B x) ∂μ := by
  have hi (i j : Fin n) : operator μ hb (single i j 1) i j =
      ∫ x, B x i j * B x j i ∂μ := by
    have hg := (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)).integral_comp_comm
      (Coherent.integrable_cont (ν := μ) (continuous hb (single i j 1)))
    change (∫ x, (trace (single i j 1 * B x) • B x) i j ∂μ) =
      operator μ hb (single i j 1) i j at hg
    rw [← hg]
    simp only [trace_single_mul,mul_one,Matrix.smul_apply,smul_eq_mul,mul_comm]
  have hj (i j : Fin n) : Integrable (fun x => B x i j * B x j i) μ :=
    Coherent.integrable_cont ((hb.matrix_elem i j).mul (hb.matrix_elem j i))
  simp only [trace,diag_apply,Matrix.mul_apply,hi]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hj i j]
  exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun j _ => hj i j).symm

theorem norm (hn : 1 < n) (hb : Continuous B) (h : Invariant μ B)
    (hs : ∀ᵐ x ∂μ, (B x).IsHermitian) (ht : ∀ᵐ x ∂μ, trace (B x) = 0)
    {Q : SquareMatrix n} (hq : Q.IsHermitian) (hz : trace Q = 0)
    (hm : trace (Q*Q) = n) :
    ((n:ℝ)^2-1)*(∫ x, RankOne.scalar Q (B x)^2 ∂μ) = n*(∫ x, work (B x) ∂μ) := by
  have ho : operator μ hb 1 = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ht] with x hx
    simp [hx]
  obtain ⟨c,hc,he⟩ := (rotate hb h).traceless hn ho
  rw [matrix_units] at he
  have hi : (∫ x, trace (Q * B x)^2 ∂μ) = c*n := by
    rw [← coefficient hb,hc Q hz,Matrix.mul_smul,trace_smul,hm,smul_eq_mul]
  have hj : (∫ x, trace (Q * B x)^2 ∂μ) =
      (((∫ x, RankOne.scalar Q (B x)^2 ∂μ) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [hs] with x hx
    have hh : conj (trace (Q * B x)) = trace (Q * B x) := by
      rw [starRingEnd_apply,← trace_conjTranspose,conjTranspose_mul,hx.eq,hq.eq,trace_mul_comm]
    rw [RankOne.scalar,Complex.ofReal_pow,Complex.conj_eq_iff_re.mp hh]
  have hw : (∫ x, work (B x) ∂μ) = (∫ x, trace (B x * B x) ∂μ).re :=
    integral_re (Coherent.integrable_cont (hb.matrix_mul hb).matrix_trace)
  rw [hw,he]
  have hi' := congrArg Complex.re (hj.symm.trans hi)
  simp [sq] at hi' ⊢
  rw [hi']
  ring

end Probe

end Kpz.Profile.UniformColour.Certificate.Angular
