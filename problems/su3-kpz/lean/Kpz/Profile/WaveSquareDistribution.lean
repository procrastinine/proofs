import Kpz.Profile.WaveSquareSamplingLaw

/-!
# Existence and uniqueness of the finite-colour square law

For fixed durations there is only one possible joint distribution of the
four limiting analytic matrix curves. Every admissible sequence of finite
products converges to it. The description uses the exact incoming moments
and the factorization identity, without additional stochastic input.
-/

noncomputable section

open Matrix Filter Metric MeasureTheory ProbabilityTheory Kpz.Profile.Scatter
open scoped Topology ENNReal ComplexConjugate Matrix.Norms.Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

open Square Square.Disk

variable {n : ℕ} [NeZero n] {u x : ℝ} {T : Bool → ℝ}
  {μ ν : ProbabilityMeasure (Table n)}

structure SquareLaw (T : Bool → ℝ) (ν : ProbabilityMeasure (Table n)) : Prop where
  factored : ∀ᵐ A ∂(ν : Measure (Table n)), A.Factorization
  independent : Table.Starts (ν : Measure (Table n))
  tests : ∀ e : Bool, ∀ k : ℕ, ∀ (s : Fin k → Bool) (i : Fin k → Channel n),
    (∫ A : Table n, monomial s i (A.grid e) ∂(ν : Measure (Table n))) = target n (T e) s i

theorem SquareLaw.unique (h : SquareLaw T μ) (h' : SquareLaw T ν) : μ = ν :=
  ProbabilityMeasure.toMeasure_injective (Table.determined h.factored h'.factored
    h.independent h'.independent fun e k s i => (h.tests e k s i).trans (h'.tests e k s i).symm)

namespace Mesh

variable (m : Mesh n u x)

lemma limit_law {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (ht : Tendsto (m.law ∘ φ) atTop (𝓝 ν)) : SquareLaw (length u x) ν := by
  refine ⟨m.factorization_ae hφ ht,
    independent_limit (Table.edge_continuous false false) (Table.edge_continuous true false)
      (fun j => m.independent (φ j) false) ht,?_⟩
  intro e k s i
  let f := BoundedContinuousFunction.mkOfCompact
    (⟨monomial s i,continuous_monomial s i⟩ : C((Channel n → UnitDisk),ℂ))
  let F := f.compContinuous (⟨Table.side e,Table.side_continuous e⟩ :
    C(Table n,(Channel n → UnitDisk)))
  exact tendsto_nhds_unique
    ((ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp ht F)
    ((m.tests e s i).comp hφ)

theorem converge (h : SquareLaw (length u x) ν) :
    Tendsto m.law atTop (𝓝 ν) := by
  apply tendsto_of_subseq_tendsto
  intro φ hφ
  obtain ⟨η,ψ,hψ,ht⟩ := m.cluster_along φ
  have he := m.limit_law (φ := φ ∘ ψ) (hφ.comp hψ.tendsto_atTop) ht
  exact ⟨ψ,(he.unique h) ▸ ht⟩

theorem distribution :
    ∃ ν : ProbabilityMeasure (Table n), SquareLaw (length u x) ν ∧
      Tendsto m.law atTop (𝓝 ν) := by
  obtain ⟨ν,φ,hφ,ht⟩ := m.cluster
  have h := m.limit_law hφ.tendsto_atTop ht
  exact ⟨ν,h,m.converge h⟩

end Mesh

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
