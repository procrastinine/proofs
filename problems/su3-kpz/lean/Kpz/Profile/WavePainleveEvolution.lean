module

public import Kpz.Profile.WavePainleveEvolutionMoments
public import Kpz.Profile.WavePainleveEvolutionPotentialFlow
public import Kpz.Profile.WavePainleveEvolutionKP

/-!
# The evolution selected by the Schur limit

A single scalar solution and tilt family give the evolution for all
positive times and every position. The same choice gives both endpoints
and all intermediate logarithmic potentials in the KP-II family.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory

namespace Kpz.Profile.Painleve.Evolution

/-- The distribution, its evolution, the spin observable and the KP-II
family are obtained simultaneously from the Schur construction. -/
theorem exists_evolution :
    ∃ (T : Tilt) (H F : ℝ → ℝ), Weight T.q 1 H F ∧
      ∀ t : ℝ, 0 < t → ∀ x : ℝ,
        (Integrable (rho T t x) ∧ (∫ r, rho T t x r) = 1) ∧
        (∫ r, r * rho T t x r) = 0 ∧
        ReferenceIntegral 0 |y t x| ((∫ r, r^2 * rho T t x r) / (2*(a t)^2)) ∧
        (∫ r, Q T t x r * rho T t x r) =
          (∫ z, T.q z^2 ∂(Schur.edgeLaw T (y t x) : Measure ℝ)) / (a t)^2 ∧
        ∀ r : ℝ,
          0 ≤ rho T t x r ∧
          (∫ z in Iic r, rho T t x z) = U T t x r ∧
          HasDerivAt (U T t x) (rho T t x r) r ∧
          HasDerivAt (fun w => U T w x r) (2 * deriv (fun z => Q T t x z * U T t x z) r -
            iteratedDeriv 3 (U T t x) r / 3) t ∧
          (∀ A B, Admissible A B → potentialKP (logTau T F A B) t x r = 0 ∧
            KP (phi T F A B) t x r = 0) ∧
          phi T F 1 0 t x r = -Q T t x r ∧
          HasDerivAt (fun b => phi T F 1 b t x r) (rho T t x r) 0 := by
  obtain ⟨T⟩ := Schur.Rectangle.tilt_exists
  obtain ⟨H,F,hw,_⟩ := T.scalar.weight (by norm_num : (1:ℝ) ∈ Icc (0:ℝ) 1)
  exact ⟨T,H,F,hw,fun t ht x =>
    ⟨rho_mass T ht x,(rho_mean T ht x).2,variance_height T ht x,
      (spin_readout T ht x).2,fun r =>
        ⟨rho_nonneg T ht x r,U_integral T ht x r,U_auxiliary T x r t,airy T ht x r,
          fun _ _ h => ⟨potential_equation hw ht x r h,kp_equation hw ht x r h⟩,
          phi_zero hw ht x r,phi_tangent hw ht x r⟩⟩⟩

end Kpz.Profile.Painleve.Evolution
