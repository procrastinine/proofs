module

public import Mbl.Probability.Kernel
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower

/-!
# Rank and size of determinant kernels

A determinant with rows depending linearly on one set of variables
factors through an exterior power. Its rank bound counts subsets, so it
is exponential in the one-particle dimension even for an extensive
number of rows. For orthonormal rows the usual Cauchy–Schwarz inequality
in that same exterior power bounds an overlap by one.
-/

@[expose] public section
noncomputable section

open Finset Matrix Module

namespace Mbl.Probability

variable {k : ℕ}

/-- Determinants may be evaluated in an algebra that records several
orders of variation. Real multilinearity already suffices for the rank. -/
theorem KernelRank.det_of_rows {X E R : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [CommRing R] [Module ℝ R] [IsScalarTower ℝ R R]
    (row : X → E →ₗ[ℝ] Fin k → R) (v : X → Fin k → E) (p : R →ₗ[ℝ] ℝ) :
    KernelRank (fun x y => p (Matrix.of fun i => row x (v y i)).det)
      ((finrank ℝ E).choose k) := by
  let d : (Fin k → R) [⋀^Fin k]→ₗ[R] R := Matrix.detRowAlternating
  let d' : (Fin k → R) [⋀^Fin k]→ₗ[ℝ] R :=
    { toMultilinearMap := d.toMultilinearMap.restrictScalars ℝ
      map_eq_zero_of_eq' := fun w _ _ h hne => d.map_eq_zero_of_eq w h hne }
  rw [← exteriorPower.finrank_eq]
  refine KernelRank.of_linear
    (fun x => p.comp (exteriorPower.alternatingMapLinearEquiv (d'.compLinearMap (row x))))
    (fun y => exteriorPower.ιMulti ℝ k (v y)) ?_
  intro x y
  rw [LinearMap.comp_apply, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

variable {I : Type*} [Fintype I]

/-- All overlaps, even between different orthonormal families, have
determinant of magnitude at most one. -/
theorem abs_det_dot_le (x y : Fin k → I → ℝ)
    (hx : ∀ i j, x j ⬝ᵥ x i = if i = j then 1 else 0)
    (hy : ∀ i j, y j ⬝ᵥ y i = if i = j then 1 else 0) :
    |(Matrix.of fun i j => x j ⬝ᵥ y i).det| ≤ 1 := by
  let r (u : Fin k → I → ℝ) (a : Fin k) : EuclideanSpace ℝ I := WithLp.toLp 2 (u a)
  let w (u : Fin k → I → ℝ) := exteriorPower.ιMulti ℝ k (r u)
  have he (u v : Fin k → I → ℝ) :
      inner ℝ (w u) (w v) = (Matrix.of fun i j => u j ⬝ᵥ v i).det := by
    rw [show w = (fun u => exteriorPower.ιMulti ℝ k (r u)) by rfl,
      exteriorPower.inner_ιMulti_ιMulti]
    simp only [r, PiLp.inner_apply, Real.inner_apply, dotProduct]
  have hn (u : Fin k → I → ℝ)
      (hu : ∀ i j, u j ⬝ᵥ u i = if i = j then 1 else 0) : ‖w u‖ = 1 := by
    have h : ‖w u‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, he]
      have h1 : (Matrix.of fun i j => u j ⬝ᵥ u i) = 1 := by
        ext i j
        rw [Matrix.of_apply, Matrix.one_apply, hu]
      rw [h1, det_one]
    nlinarith [norm_nonneg (w u)]
  have h := norm_inner_le_norm (𝕜 := ℝ) (w x) (w y)
  rwa [he, Real.norm_eq_abs, hn x hx, hn y hy, one_mul] at h

end Mbl.Probability
