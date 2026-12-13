import Kpz.Profile.WaveSphereDiscrete
import Kpz.Profile.WaveSphereFields
import Kpz.Profile.WaveSphereHeat

/-!
# Uniqueness of the spherical Brownian reflection limit

A sphere in ambient dimension `n` has dimension `n-1`. We use its
Brownian transition law with generator one half of the spherical
Laplacian. The incoming paths can be coupled arbitrarily, provided
that they start at the same point. Every conclusion concerns the
discrete reflection scheme with bilinear interpolation.
-/

noncomputable section

open scoped NNReal
open Real Matrix Filter Set MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate Topology Matrix.Norms.L2Operator ProbabilityTheory

namespace Kpz.Profile.Sphere

open Steps Kpz.Profile.Sphere.Dyadic

namespace Path

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ 𝒢 : Filtration ℝ mΩ} {n : ℕ} {X Y : Path Ω n} {a b : ℝ}

/-- The limiting field is continuous with values on the sphere and
has the original traces on both axes. On every bounded square
the interpolants converge with every power rate below one half.
Their laws converge weakly in the compact-open topology. -/
theorem Heat.reflections (hX : X.Heat μ ℱ a) (hY : Y.Heat μ 𝒢 b)
    (hn : 1 ≤ n) (h : ∀ ω, X.x 0 ω = Y.x 0 ω) :
    let D := X.rectangle Y h
    (∀ᵐ ω ∂μ, Converges (D ω) ∧
      (∀ p : Quadrant, ‖result (D ω) p‖ = 1) ∧
      (∀ s : ℝ≥0, result (D ω) (s,0) = X.x s ω) ∧
      (∀ t : ℝ≥0, result (D ω) (0,t) = Y.x t ω)) ∧
    TendstoInDistribution (fun m ω => field (D ω) m) atTop (fun ω => result (D ω))
      (fun _ => μ) μ := by
  intro D
  have hc : ∀ᵐ ω ∂μ, Converges (D ω) := (hX.radial hn).dyadic_wave (hY.radial hn) h
  refine ⟨?_,field_law hc (fun m i => (hX.adapted _ (node_nonneg m i)).mono (ℱ.le _) le_rfl)
    (fun m j => (hY.adapted _ (node_nonneg m j)).mono (𝒢.le _) le_rfl)⟩
  filter_upwards [hc,hX.continuous,hY.continuous] with ω hω hx hy
  refine ⟨hω,fun p => ?_,fun s => ?_,fun t => ?_⟩
  · rw [hω.result_apply]
    exact hω.unit _ _ p.1.2 p.2.2
  · rw [hω.result_apply]
    exact hω.bottom h s.2 (hx _ s.2)
  rw [hω.result_apply]
  exact hω.left h t.2 (hy _ t.2)

/-- In the time variables of the original, speed-one paths, the
horizontal and vertical mesh lengths are `a·2⁻ᵐ` and `b·2⁻ᵐ`.
The resulting field is parametrized by the two rescaled times. -/
def sampled (X Y : Path Ω n) (h : ∀ ω, X.x 0 ω = Y.x 0 ω) (a b : ℝ) :=
  (X.clock a).rectangle (Y.clock b) (fun ω => by simp [clock,h])

theorem Heat.prefactors (hX : X.Heat μ ℱ 1) (hY : Y.Heat μ 𝒢 1)
    (hn : 1 ≤ n) (h : ∀ ω, X.x 0 ω = Y.x 0 ω) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let D := X.sampled Y h a b
    (∀ᵐ ω ∂μ, Converges (D ω) ∧
      (∀ p : Quadrant, ‖result (D ω) p‖ = 1) ∧
      (∀ s : ℝ≥0, result (D ω) (s,0) = X.x (a*s) ω) ∧
      (∀ t : ℝ≥0, result (D ω) (0,t) = Y.x (b*t) ω)) ∧
    TendstoInDistribution (fun m ω => field (D ω) m) atTop (fun ω => result (D ω))
      (fun _ => μ) μ :=
  (hX.speedup ha).reflections (hY.speedup hb) hn (fun ω => by simp [clock,h])

/-- Every subsequential limit in law agrees with the law of the
field constructed on the original boundary probability space. -/
theorem Heat.unique (hX : X.Heat μ ℱ a) (hY : Y.Heat μ 𝒢 b)
    (hn : 1 ≤ n) (h : ∀ ω, X.x 0 ω = Y.x 0 ω)
    {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {V : Ω' → C(Quadrant,Vec n)} {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hv : TendstoInDistribution
      (fun m ω => field (X.rectangle Y h ω) (φ m)) atTop V (fun _ => μ) ν) :
    ν.map V = μ.map (fun ω => result (X.rectangle Y h ω)) :=
  unique_subsequence (hX.reflections hY hn h).2 hφ hv

end Path
end Kpz.Profile.Sphere
