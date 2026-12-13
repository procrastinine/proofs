import Kpz.Profile.WaveSphereQuadrant
import Kpz.Profile.WaveSphereMoments
import Kpz.Profile.WaveSphereMesh

/-!
# Almost sure convergence for the discrete reflection scheme

Neither the stochastic boundary estimate nor the deterministic
rectangle comparison uses independence of the two incoming paths.
Each axis may have its own filtration and moment constant.
-/

noncomputable section

open Real Matrix Filter Set MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate Topology Matrix.Norms.L2Operator ProbabilityTheory

namespace Kpz.Profile.Sphere

open Steps Kpz.Profile.Sphere.Dyadic

namespace Path
namespace Radial

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ mΩ} {n : ℕ} {X : Path Ω n} {H s t h : ℝ} {A : Set Ω}
  {Y : Path Ω n} {𝒢 : Filtration ℝ mΩ} {K : ℝ}

/-- Almost surely the two axes meet the hypotheses of the deterministic
convergence theorem for every rational exponent below one half. -/
lemma joint_axes (hX : X.Radial μ ℱ H) (hY : Y.Radial μ 𝒢 K)
    (h : ∀ ω, X.x 0 ω = Y.x 0 ω) (C : Clifford n) :
    ∀ᵐ ω ∂μ, ∀ N : ℕ, ∀ p : ℚ, 0 < (p:ℝ) → (p:ℝ) < 1/2 →
      ∃ L : ℝ, 1 ≤ L ∧
        Regular (X.axis C ω) p L N ∧ Regular (Y.axis C ω) p L N ∧
        ∀ᶠ m in atTop, Good C (X.rectangle Y h ω) (X.axis C ω) (Y.axis C ω) 15 p L N N m := by
  refine ae_all_iff.mpr fun N => ae_all_iff.mpr fun p =>
    ae_all_iff.mpr fun hp => ae_all_iff.mpr fun hp' => ?_
  have hN : (N:ℝ)+1 ≤ ((N+1:ℕ):ℝ) := by push_cast; exact le_rfl
  filter_upwards [hX.increments hp' (N+1),hX.successive C hp' (N+1),
    hY.increments hp' (N+1),hY.successive C hp' (N+1)] with ω hx hx' hy hy'
  obtain ⟨A,hA⟩ := axis_regular hp hN hx hx'
  obtain ⟨B,hB⟩ := axis_regular hp hN hy hy'
  let L := max 1 (max A B)
  have h₁ := hA L ((le_max_left _ _).trans (le_max_right _ _))
  have h₂ := hB L ((le_max_right _ _).trans (le_max_right _ _))
  exact ⟨L,le_max_left _ _,h₁.1,h₂.1,h₁.2.and h₂.2⟩

/-- Full-sequence, almost sure convergence on the quadrant with
every power rate below one half, on a common event. -/
theorem dyadic_wave (hX : X.Radial μ ℱ H) (hY : Y.Radial μ 𝒢 K)
    (h : ∀ ω, X.x 0 ω = Y.x 0 ω) :
    ∀ᵐ ω ∂μ, Converges (X.rectangle Y h ω) := by
  filter_upwards [hX.joint_axes hY h (Clifford.standard n)] with ω hω
  exact converges (C := Clifford.standard n) (by intro x y; simp [rectangle,mesh,node])
    (fun N p hp hp' => ⟨_,_,hω N p hp hp'⟩)

end Radial
end Path
end Kpz.Profile.Sphere
