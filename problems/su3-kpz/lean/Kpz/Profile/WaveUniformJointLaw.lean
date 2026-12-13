import Kpz.Profile.WaveUniformRectangle
import Kpz.Profile.WaveUniformWeak

/-!
# Distribution of the two corner currents

Both marginal energies are fixed before taking any limit. The
parallelogram identity then turns weak convergence of the pair
into convergence of the energy of their difference whenever the
limiting marginals have the specified Brownian second moments.
-/

noncomputable section

open Matrix MeasureTheory Filter Kpz.Profile.Scatter
open scoped Matrix.Norms.L2Operator Topology ComplexOrder

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

variable {n : ℕ} {ι : Type}

def quadratic (X : SquareMatrix n) := (trace (Xᴴ * X)).re

lemma quadratic_nonneg (X : SquareMatrix n) : 0 ≤ quadratic X :=
  (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self X).trace_nonneg).1

lemma quadratic_continuous : Continuous (quadratic (n := n)) :=
  Complex.continuous_re.comp (continuous_id.matrix_conjTranspose.matrix_mul continuous_id).matrix_trace

lemma current_adjoint (s : ι → RowLabel) (L : List ι) (p : ι → Plane (Fin n)) :
    (current s L p)ᴴ = current s L p := by
  induction L with
  | nil => simp [current]
  | cons i L ih =>
    change (spin s p i + current s L p)ᴴ = spin s p i + current s L p
    have hP : (p i).valᴴ = (p i).val := (p i).property.isSelfAdjoint
    simp only [conjTranspose_add,ih,spin,conjTranspose_smul,conjTranspose_sub,hP,
      conjTranspose_one,Complex.star_def,Complex.conj_ofReal,map_inv₀,map_natCast]

lemma quadratic_current (s : ι → RowLabel) (L : List ι) (p : ι → Plane (Fin n)) :
    quadratic (current s L p) = work (current s L p) := by
  rw [quadratic,current_adjoint,work]

lemma quadratic_difference (s : ι → RowLabel) (L M : List ι)
    (T : (ι → Plane (Fin n)) → ι → Plane (Fin n)) (p : ι → Plane (Fin n)) :
    quadratic (current s L p - current s M (T p)) = work (difference s L M T p) := by
  rw [quadratic,conjTranspose_sub,current_adjoint,current_adjoint,work,difference]

abbrev Corners (n : ℕ) := SquareMatrix n × SquareMatrix n

def minusCost (z : Corners n) := quadratic (z.1 - z.2)
def plusCost (z : Corners n) := quadratic (z.1 + z.2)
def marginals (z : Corners n) := quadratic z.1 + quadratic z.2

lemma minus_continuous : Continuous (minusCost (n := n)) :=
  quadratic_continuous.comp (continuous_fst.sub continuous_snd)
lemma plus_continuous : Continuous (plusCost (n := n)) :=
  quadratic_continuous.comp (continuous_fst.add continuous_snd)
lemma marginals_continuous : Continuous (marginals (n := n)) :=
  (quadratic_continuous.comp continuous_fst).add (quadratic_continuous.comp continuous_snd)

lemma cost_sum (z : Corners n) : minusCost z + plusCost z = 2 * marginals z := by
  simp only [minusCost,plusCost,marginals,quadratic,conjTranspose_sub,conjTranspose_add,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add,trace_sub,trace_add,
    Complex.sub_re,Complex.add_re]
  ring

lemma cost_integrable {μ : Measure (Corners n)} (h : Integrable marginals μ) :
    Integrable minusCost μ ∧ Integrable plusCost μ := by
  constructor
  · refine (h.const_mul 2).mono' minus_continuous.aestronglyMeasurable (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ minusCost z from quadratic_nonneg _),← cost_sum]
    exact le_add_of_nonneg_right (quadratic_nonneg _)
  refine (h.const_mul 2).mono' plus_continuous.aestronglyMeasurable (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ plusCost z from quadratic_nonneg _),← cost_sum]
  exact le_add_of_nonneg_left (quadratic_nonneg _)

lemma cost_expectations {μ : Measure (Corners n)} (h : Integrable marginals μ) :
    (∫ z, minusCost z ∂μ) + (∫ z, plusCost z ∂μ) = 2 * ∫ z, marginals z ∂μ := by
  obtain ⟨hi,hj⟩ := cost_integrable h
  rw [← integral_add hi hj,← integral_const_mul]
  exact integral_congr_ae (.of_forall cost_sum)

theorem cost_tendsto {μ : ProbabilityMeasure (Corners n)} {ν : ℕ → ProbabilityMeasure (Corners n)}
    (h : Tendsto ν atTop (𝓝 μ))
    (hi : Integrable marginals (μ : Measure (Corners n)))
    (hj : ∀ j, Integrable marginals (ν j : Measure (Corners n)))
    (ht : Tendsto (fun j => ∫ z, marginals z ∂(ν j : Measure (Corners n)))
      atTop (𝓝 (∫ z, marginals z ∂(μ : Measure (Corners n))))) :
    Tendsto (fun j => ∫ z, minusCost z ∂(ν j : Measure (Corners n)))
      atTop (𝓝 (∫ z, minusCost z ∂(μ : Measure (Corners n)))) := by
  apply weak_parts h minus_continuous plus_continuous (fun z => quadratic_nonneg _)
    (fun z => quadratic_nonneg _) (cost_integrable hi).1 (cost_integrable hi).2
    (fun j => (cost_integrable (hj j)).1) (fun j => (cost_integrable (hj j)).2)
  simp_rw [cost_expectations hi,fun j => cost_expectations (hj j)]
  exact ht.const_mul 2

namespace Rectangle

variable [Fintype ι] [NeZero n] {s : ι → RowLabel} {L M : List ι}
  (D : Rectangle n s L M)

def observed (p : ι → Plane (Fin n)) : Corners n := (current s L p,current s M (D.map p))

lemma observed_continuous : Continuous D.observed :=
  (current_continuous _ _).prodMk ((current_continuous _ _).comp D.continuous)

def joint : ProbabilityMeasure (Corners n) :=
  ProbabilityMeasure.map (⟨ArrayLaw n ι,inferInstance⟩ : ProbabilityMeasure (ι → Plane (Fin n)))
    D.observed

lemma average {f : Corners n → ℝ} (hf : Continuous f) :
    (∫ z, f z ∂(D.joint : Measure (Corners n))) = ∫ p, f (D.observed p) ∂ArrayLaw n ι :=
  integral_map (μ := ArrayLaw n ι) D.observed_continuous.aemeasurable hf.aestronglyMeasurable

theorem integrable {f : Corners n → ℝ} (hf : Continuous f) :
    Integrable f (D.joint : Measure (Corners n)) :=
  (integrable_map_measure (μ := ArrayLaw n ι) hf.aestronglyMeasurable
    D.observed_continuous.aemeasurable).mpr
      (Coherent.integrable_cont (hf.comp D.observed_continuous))

theorem joint_marginals :
    (∫ z, marginals z ∂(D.joint : Measure (Corners n))) / n =
      (1-((n:ℝ)^2)⁻¹)*(duration n s L + duration n s M) := by
  rw [D.average marginals_continuous]
  simp only [marginals,observed,quadratic_current]
  have hg : Continuous (fun p => current s M (D.map p)) := (current_continuous s M).comp D.continuous
  rw [integral_add (work_integrable (current_continuous _ _)) (work_integrable hg),
    add_div,D.incoming,D.outgoing,mul_add]

theorem joint_difference :
    (∫ z, minusCost z ∂(D.joint : Measure (Corners n))) =
      ∫ p, work (difference s L M D.map p) ∂ArrayLaw n ι := by
  rw [D.average minus_continuous]
  exact integral_congr_ae (.of_forall (quadratic_difference s L M D.map))

end Rectangle

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
