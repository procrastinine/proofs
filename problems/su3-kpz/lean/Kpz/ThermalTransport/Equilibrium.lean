import Kpz.ThermalCurrent.Weak

/-!
# The Hilbert space of equilibrium fluctuations

The dense subspace consists of centered local observables. We use
stationarity, the local equation of motion and a bound on their pairings
uniform on each bounded interval of time. Only a summable majorant with
two powers of the spatial displacement is needed. Exponential clustering
and finite propagation give such a bound for a thermal chain.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace ComplexConjugate

namespace Kpz.ThermalTransport

/-- In an equilibrium representation, the local commutator of each local
observable is local again. A derivative is taken along the real time flow,
so the factor of $i$ is included in the derivative vector. -/
structure Equilibrium (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  T : ℤ → H →ₗᵢ[ℂ] H
  U : ℝ → H →L[ℂ] H
  zero : ∀ v, T 0 v = v
  add : ∀ x y v, T x (T y v) = T (x + y) v
  group : Inputs.UGroup U
  commute : ∀ x t v, T x (U t v) = U t (T x v)
  core : Submodule ℂ H
  dense : Dense (core : Set H)
  shift : ∀ x v, v ∈ core → T x v ∈ core
  generator : ∀ v ∈ core, ∃ w ∈ core, ∀ t, HasDerivAt (fun s => U s v) (U t w) t
  decay : ∀ a ∈ core, ∀ b ∈ core, ∀ R : ℝ, ∃ f : ℤ → ℝ,
    Summable (fun m : ℤ => (1 + (m:ℝ)^2) * f m) ∧
      ∀ m t, |t| ≤ R → ‖⟪a,T m (U t b)⟫_ℂ‖ ≤ f m

namespace Equilibrium

open Setting

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : Equilibrium H) {a b v w : H}

theorem time_zero (v : H) : E.U 0 v = v := by
  rw [E.group.zero]; rfl

theorem inner_T (x : ℤ) (a b : H) :
    ⟪E.T x a,b⟫_ℂ = ⟪a,E.T (-x) b⟫_ℂ := by
  rw [← (E.T x).inner_map_map a (E.T (-x) b), E.add, add_neg_cancel, E.zero]

theorem inner_U (t : ℝ) (a b : H) :
    ⟪E.U t a,b⟫_ℂ = ⟪a,E.U (-t) b⟫_ℂ := by
  rw [← E.group.adj, ContinuousLinearMap.adjoint_inner_right]

theorem summable_weighted (ha : a ∈ E.core) (hb : b ∈ E.core) (t : ℝ) :
    Summable fun m : ℤ => (1 + (m:ℝ)^2) * ‖⟪a,E.T m (E.U t b)⟫_ℂ‖ := by
  obtain ⟨f,hf,h⟩ := E.decay a ha b hb |t|
  exact Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun m => mul_le_mul_of_nonneg_left (h m t le_rfl) (by positivity)) hf

theorem summable_corr (ha : a ∈ E.core) (hb : b ∈ E.core) (t : ℝ) :
    Summable fun m : ℤ => ‖⟪a,E.T m (E.U t b)⟫_ℂ‖ := by
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun _ => le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (sq_nonneg _)))
    (E.summable_weighted ha hb t)

/-- The spatial Fourier transform in the unsymmetrized state. -/
def phi (a b : H) (k t : ℝ) : ℂ :=
  ∑' m : ℤ, ph k m * ⟪a,E.T m (E.U t b)⟫_ℂ

theorem summable_phi (ha : a ∈ E.core) (hb : b ∈ E.core) (k t : ℝ) :
    Summable fun m : ℤ => ph k m * ⟪a,E.T m (E.U t b)⟫_ℂ := by
  exact Summable.of_norm (by simpa only [norm_mul, norm_ph, one_mul] using E.summable_corr ha hb t)

theorem continuous_phi (ha : a ∈ E.core) (hb : b ∈ E.core) (t : ℝ) :
    Continuous fun k => E.phi a b k t :=
  continuous_tsum (fun m => (continuous_ph m).mul continuous_const)
    (E.summable_corr ha hb t) (fun m k => by rw [norm_mul,norm_ph,one_mul])

/-- Spatial clustering passes to the entire centered Hilbert space by
density and the uniform boundedness of the translations. -/
theorem cluster (a b : H) :
    Tendsto (fun n : ℕ => ⟪a,E.T n b⟫_ℂ) atTop (𝓝 0) := by
  have hlocal (b : H) (hb : b ∈ E.core) (a : H) :
      Tendsto (fun n : ℕ => ⟪a,E.T n b⟫_ℂ) atTop (𝓝 0) := by
    rw [← inner_zero_right (𝕜 := ℂ) a]
    refine Fibre.tendsto_inner_of_dense (C := ‖b‖)
      (Eventually.of_forall fun n => by rw [LinearIsometry.norm_map]) E.dense ?_ a
    intro x hx
    rw [inner_zero_right]
    have hl := (E.summable_corr hx hb 0).of_norm.tendsto_cofinite_zero
    simpa only [E.time_zero, Function.comp_def] using
      hl.comp (Function.Injective.tendsto_cofinite (f := fun n : ℕ => (n:ℤ))
        Int.ofNat_injective |>.mono_left atTop_le_cofinite)
  have h : Tendsto (fun n : ℕ => ⟪b,E.T (-(n:ℤ)) a⟫_ℂ) atTop (𝓝 0) := by
    rw [← inner_zero_right (𝕜 := ℂ) b]
    refine Fibre.tendsto_inner_of_dense (C := ‖a‖)
      (Eventually.of_forall fun n => by rw [LinearIsometry.norm_map]) E.dense ?_ b
    intro x hx
    simpa only [inner_zero_right,inner_conj_symm,← E.inner_T,map_zero,Function.comp_def] using
      (Complex.continuous_conj.tendsto _).comp (hlocal x hx a)
  simpa only [← E.inner_T,Function.comp_def,map_zero, inner_conj_symm] using (Complex.continuous_conj.tendsto _).comp h

end Equilibrium
end Kpz.ThermalTransport
