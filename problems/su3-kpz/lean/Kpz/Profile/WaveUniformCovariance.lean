import Kpz.Profile.WaveUniformJointLaw

/-!
# Convergence of the mixed moment at the two corners

One can pass to the limit without estimating fourth moments of
the crossing. The two path lengths determine the total second
moment, so no second moment can disappear if the weak limit has
the prescribed marginal variances.
-/

noncomputable section

open Matrix MeasureTheory Filter Kpz.Profile.Scatter
open scoped Matrix.Norms.L2Operator Topology

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

variable {n : ℕ}

def mixed (z : Corners n) := (trace (z.1ᴴ * z.2)).re

lemma mixed_continuous : Continuous (mixed (n := n)) :=
  Complex.continuous_re.comp (continuous_fst.matrix_conjTranspose.matrix_mul continuous_snd).matrix_trace

lemma mixed_formula (z : Corners n) : mixed z = (marginals z - minusCost z)/2 := by
  have he : (trace (z.1ᴴ * z.2)).re = (trace (z.2ᴴ * z.1)).re := by
    rw [← conjTranspose_conjTranspose z.1,← conjTranspose_mul,trace_conjTranspose,conjTranspose_conjTranspose]
    rfl
  simp only [mixed,marginals,minusCost,quadratic,conjTranspose_sub,
    Matrix.sub_mul,Matrix.mul_sub,trace_sub,Complex.sub_re]
  linarith only [he]

def cornerCovariance (μ : ProbabilityMeasure (Corners n)) :=
  (∫ z, mixed z ∂(μ : Measure (Corners n))) * n / ((n:ℝ)^2-1)

lemma measured_formula {μ : ProbabilityMeasure (Corners n)}
    (hi : Integrable marginals (μ : Measure (Corners n))) :
    cornerCovariance μ = (((∫ z, marginals z ∂(μ : Measure (Corners n))) -
      (∫ z, minusCost z ∂(μ : Measure (Corners n))))/2) * n / ((n:ℝ)^2-1) := by
  simp_rw [cornerCovariance,mixed_formula]
  rw [integral_div,integral_sub hi (cost_integrable hi).1]

theorem measured_tendsto {μ : ProbabilityMeasure (Corners n)} {ν : ℕ → ProbabilityMeasure (Corners n)}
    (h : Tendsto ν atTop (𝓝 μ))
    (hi : Integrable marginals (μ : Measure (Corners n)))
    (hj : ∀ j, Integrable marginals (ν j : Measure (Corners n)))
    (ht : Tendsto (fun j => ∫ z, marginals z ∂(ν j : Measure (Corners n)))
      atTop (𝓝 (∫ z, marginals z ∂(μ : Measure (Corners n))))) :
    Tendsto (fun j => cornerCovariance (ν j)) atTop (𝓝 (cornerCovariance μ)) := by
  simp_rw [measured_formula hi,fun j => measured_formula (hj j)]
  exact (((ht.sub (cost_tendsto h hi hj ht)).div_const _).mul_const _).div_const _

namespace Rectangle

variable [NeZero n] {ι : Type} [Fintype ι] {s : ι → RowLabel} {L M : List ι}

lemma joint_covariance (D : Rectangle n s L M) : cornerCovariance D.joint = D.covariance := by
  rw [cornerCovariance,D.average mixed_continuous]
  simp only [mixed,observed,current_adjoint,covariance,scalar]

section Limit

variable {I : ℕ → Type} [∀ j, Fintype (I j)] {a : ∀ j, I j → RowLabel}
  {P Q : ∀ j, List (I j)} {u v : ℝ} {μ : ProbabilityMeasure (Corners n)}
  (D : ∀ j, Rectangle n (a j) (P j) (Q j))

theorem marginal_limit
    (hP : Tendsto (fun j => duration n (a j) (P j)) atTop (𝓝 u))
    (hQ : Tendsto (fun j => duration n (a j) (Q j)) atTop (𝓝 v)) :
    Tendsto (fun j => ∫ z, marginals z ∂((D j).joint : Measure (Corners n)))
      atTop (𝓝 ((1-((n:ℝ)^2)⁻¹)*(u+v)*n)) := by
  have h := ((hP.add hQ).const_mul (1-((n:ℝ)^2)⁻¹)).mul_const (n:ℝ)
  refine h.congr' (.of_forall fun j => ?_)
  rw [← (D j).joint_marginals,div_mul_cancel₀ _ (by exact_mod_cast NeZero.ne n)]

theorem covariance_limit
    (hP : Tendsto (fun j => duration n (a j) (P j)) atTop (𝓝 u))
    (hQ : Tendsto (fun j => duration n (a j) (Q j)) atTop (𝓝 v))
    (h : Tendsto (fun j => (D j).joint) atTop (𝓝 μ))
    (hi : Integrable marginals (μ : Measure (Corners n)))
    (hs : (∫ z, marginals z ∂(μ : Measure (Corners n))) = (1-((n:ℝ)^2)⁻¹)*(u+v)*n) :
    Tendsto (fun j => (D j).covariance) atTop (𝓝 (cornerCovariance μ)) := by
  have ht := marginal_limit D hP hQ
  rw [← hs] at ht
  simpa only [joint_covariance] using measured_tendsto h hi
    (fun j => (D j).integrable marginals_continuous) ht

end Limit
end Rectangle

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
