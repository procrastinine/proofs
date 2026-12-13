module

public import Kpz.Profile.WaveSquareGenerator
public import Kpz.Profile.WaveSquareAnalyticSample
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Centered means of finite matrix products

For a compact family of matrices we can check analyticity and
centering entry by entry. The matrix derivative is then the limit
of the entrywise difference quotients in the operator norm.
-/

@[expose] public section

noncomputable section

open Filter Metric Set MeasureTheory Matrix
open scoped Topology Matrix.Norms.Operator

namespace Kpz.Profile.UniformColour.Certificate.Square.Increments

variable {ι : Type*} [Fintype ι]

lemma matrix_deriv {f : ℂ → Matrix ι ι ℂ} {z : ℂ} {D : Matrix ι ι ℂ}
    (h : ∀ i j, HasDerivAt (fun w => f w i j) (D i j) z) : HasDerivAt f D z := by
  apply (hasDerivAt_iff_tendsto_slope (f := f)).mpr
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have ht := (h i j).tendsto_slope
  simp only [slope_def_module,Matrix.smul_apply,Matrix.sub_apply]
  exact ht

lemma matrix_regular {f : ℂ → Matrix ι ι ℂ}
    (h : ∀ i j, Differentiable ℂ (fun w => f w i j)) : Differentiable ℂ f :=
  fun z => (matrix_deriv (D := Matrix.of fun i j => deriv (fun w => f w i j) z)
    fun i j => (h i j z).hasDerivAt).differentiableAt

variable [DecidableEq ι] {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] [LocallyCompactSpace X]
  {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def expectations (μ : Measure Ω) (W : X → ℂ → Ω → Matrix ι ι ℂ)
    (x : X) (z : ℂ) := Matrix.of fun i j => ∫ ω, W x z ω i j ∂μ

theorem Response.matrix {W : X → ℂ → Ω → Matrix ι ι ℂ}
    (hc : ∀ i j, Continuous (fun p : (X × ℂ) × Ω => W p.1.1 p.1.2 p.2 i j))
    (hd : ∀ x ω i j, Differentiable ℂ (fun z => W x z ω i j))
    (h₀ : ∀ x ω, W x 0 ω = 1)
    (h₁ : ∀ x i j, (∫ ω, deriv (fun z => W x z ω i j) 0 ∂μ) = 0) :
    Response (expectations μ W) := by
  have h (x : X) (i j : ι) (a : ℂ) :
      AnalyticSample μ (fun z ω => W x z ω i j) a 1 := by
    have hh : Continuous (fun p : ℂ × Ω => W x p.1 p.2 i j) :=
      (hc i j).comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
    refine ⟨fun z _ => (hh.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable,
      .of_forall fun ω => (hd x ω i j).differentiableOn,?_⟩
    have hs := (isCompact_closedBall a 1).prod (isCompact_univ (X := Ω))
    obtain ⟨M,hM⟩ := hs.exists_bound_of_continuousOn hh.continuousOn
    exact ⟨fun _ => M,integrable_const _,.of_forall fun ω z hz =>
      hM (z,ω) ⟨ball_subset_closedBall hz,mem_univ _⟩⟩
  constructor
  · apply continuous_matrix
    intro i j
    simpa only [Measure.restrict_univ] using!
      continuous_parametric_integral_of_continuous (μ := μ)
        (f := fun p : X × ℂ => fun ω => W p.1 p.2 ω i j) (hc i j) isCompact_univ
  · intro x
    exact matrix_regular fun i j a =>
      ((h x i j a).first (mem_ball_self zero_lt_one)).differentiableAt
  · intro x
    ext i j : 1
    simp only [expectations,Matrix.of_apply,h₀,integral_const,probReal_univ,one_smul]
  intro x
  apply HasDerivAt.deriv
  apply matrix_deriv
  intro i j
  have he := (h x i j 0).first (mem_ball_self zero_lt_one)
  exact he.congr_deriv (h₁ x i j)

end Kpz.Profile.UniformColour.Certificate.Square.Increments
