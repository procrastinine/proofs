import Kpz.Profile.WaveSphereProduct
import Kpz.Profile.WaveSpherePredict

/-!
# Almost sure error estimates on all dyadic grids

The angular average of the error energy satisfies the conditional
estimate of the maximal inequality. This gives uniform bounds for all
prefixes of the finite products and for all smaller spectral parameters.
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
  {γ : ℝ}

omit [IsProbabilityMeasure μ] in
private lemma fine_observable (hX : X.Radial μ ℱ H) (C : Clifford n) (m i : ℕ) :
    CompactObservable ((ℱ (node m i)).prod inferInstance)
      (fun p : Ω × ℝ => X.product C (m+1) (2*i) p.1 (point p.2)) := by
  have h := hX.product_obs C (m+1) (2*i)
  rwa [node_twice] at h

theorem conditional_product (hX : X.Radial μ ℱ H) (C : Clifford n) (m i : ℕ)
    (hA : MeasurableSet[ℱ (node m i)] A) (θ : ℝ) :
    (∫ ω in A, energy (step m)
      (X.product C (m+1) (2*(i+1)) ω (point θ)) (X.product C m (i+1) ω (point θ)) ∂μ) ≤
      (1+growthRate H*step m) * (∫ ω in A, energy (step m)
        (X.product C (m+1) (2*i) ω (point θ)) (X.product C m i ω (point θ)) ∂μ) := by
  have h₁ : node m i ≤ node (m+1) (2*i+1) := by
    rw [node_next,node_twice]
    exact le_add_of_nonneg_right (step_pos _).le
  have h₂ : node (m+1) (2*i+1) ≤ node m (i+1) := by
    rw [node_next,node_twice,node_next,step_succ]
    linarith [step_pos m]
  have he : node m (i+1) - node m i ≤ step m := by rw [node_next,add_sub_cancel_left]
  have ht := @measurable_prodMk_right Ω ℝ (ℱ (node m i)) inferInstance θ
  have hf := (hX.fine_observable C m i).precomp ht
  have hp := (hX.product_obs C m i).precomp ht
  simp only [product_double,product_succ]
  exact hX.predict (C := C) (node_nonneg m i) h₁ h₂ he (step_pos _) (step_le _)
    (point_bound _) hf hp hA

/-- Almost surely, two successive levels agree through their common
mesh points to order h^γ simultaneously for every parameter in the
disk and every prefix ending before the fixed time. -/
theorem successive (hX : X.Radial μ ℱ H) (C : Clifford n) (hγ : γ < 1/2) (N : ℕ) :
    ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, ∀ i ≤ N*2^m, ∀ q : ℂ, ‖q-1‖ ≤ 10 →
      ‖X.product C (m+1) (2*i) ω q - X.product C m i ω q‖ ≤ 6*step m^γ := by
  let F := fun m i ω q => X.product C (m+1) (2*i) ω q - X.product C m i ω q
  let Y := fun m i ω θ => energy (step m)
    (X.product C (m+1) (2*i) ω (point θ)) (X.product C m i ω (point θ))
  have hf : ∀ m i ω, Hol 15 (F m i ω) :=
    fun m i ω q hq => (run_hol C _ _ q hq).sub (run_hol C _ _ q hq)
  have hy : ∀ m i, CompactObservable ((ℱ (node m i)).prod inferInstance)
      (Function.uncurry (Y m i)) :=
    fun m i => ((hX.fine_observable C m i).prod (hX.product_obs C m i)).map
      (energy_continuous _)
  have h₀ : ∀ m ω θ, Y m 0 ω θ = Kpz.CurrentBound.hn (1:Mat C.I)^2 * step m := by
    intro m ω θ
    change energy (step m) (1:Mat C.I) 1 = _
    rw [energy,sub_self,show Kpz.CurrentBound.hn (0:Mat C.I) = 0 by
      simp [Kpz.CurrentBound.hn],zero_pow (by decide : 2 ≠ 0),zero_add,mul_comm]
  exact ae_disk ℱ F Y hf hy hX.growthRate_nonneg h₀
    (fun m _ _ _ => error_square_le (step_pos m).le _ _)
    (fun m i _ hA θ => hX.conditional_product C m i hA θ) hγ N

end Radial
end Path
end Kpz.Profile.Sphere
