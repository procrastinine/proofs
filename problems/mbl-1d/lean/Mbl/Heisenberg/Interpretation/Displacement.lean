module

public import Mbl.Heisenberg.Interpretation.Profile
public import Mbl.Heisenberg.SpatialBound

/-!
# Second moment of the polarized response

The signed moment in the theorem is obtained by evolving a single
polarized spin in a finite open chain, averaging the displacement
over the disorder, and then exhausting the line. The geometric
bound on the two-site response justifies the spatial summation.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Matrix Mbl.Memory Mbl.LateTime MeasureTheory Filter
open scoped Topology ENNReal Matrix.Norms.L2Operator

variable (W t : ℝ)

/-- Single-site preparation at the origin, in a finite volume. -/
def displacement (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (t : ℝ) :=
  ∑ j ∈ Λ, (j:ℝ)^2 * normalizedTrace
    ((1 + Z Λ 0) * orbit (H Λ W ω) (Z Λ j) t)

private lemma displacement_integral (Λ : Finset ℤ) :
    (∫ ω, displacement Λ W ω t ∂disorder) =
      ∑' j : ℤ, (j:ℝ)^2 * ∫ ω, finiteCorr Λ W ω 0 j t ∂disorder := by
  simp_rw [displacement,polarized_response]
  rw [integral_finsetSum _ (fun j _ => (integrable_finiteCorr Λ W 0 j t).const_mul _),
    tsum_eq_sum (s := Λ)]
  · exact sum_congr rfl fun _ _ => integral_const_mul _ _
  · intro j hj
    simp [finiteCorr,Z,hj,normalizedTrace,orbit,mixedOrbit]

theorem displacement_limit :
    Tendsto (fun Λ => ∫ ω, displacement Λ W ω t ∂disorder) atTop (𝓝 (secondMoment W t)) := by
  simp_rw [displacement_integral]
  have ht (j : ℤ) : Tendsto (fun Λ => ∫ ω, finiteCorr Λ W ω 0 j t ∂disorder) atTop
      (𝓝 (spinProfile W j t)) := by
    simpa only [polarized_response] using spinProfile_limit W j t
  refine tendsto_tsum_of_dominated_convergence (summable_geometric_moment t)
    (fun j => (ht j).const_mul _) (Eventually.of_forall fun Λ j => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _)]
  refine mul_le_mul_of_nonneg_left (abs_integral_bound fun ω => ?_) (sq_nonneg _)
  simpa only [zero_sub,Int.natAbs_neg] using finiteCorr_decay Λ W ω 0 j t

end Mbl.Heisenberg
