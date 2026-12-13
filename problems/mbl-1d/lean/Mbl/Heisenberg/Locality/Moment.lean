module

public import Mbl.Heisenberg.Locality.Spatial
public import Mbl.Heisenberg.Moment
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The thermodynamic limit of the mean square displacement

First fix the displacement between the two sites in each correlation and
average over the initial site. The uniform exponential spatial bound is
summable even with the quadratic weight, so the limit commutes with the
sum over displacements. No sign condition on the correlation is needed.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Matrix Mbl.Memory Mbl.LateTime
open scoped Matrix.Norms.L2Operator

open MeasureTheory Filter Locality
open scoped Topology

theorem integrable_finiteMoment (Λ : Finset ℤ) (W t : ℝ) :
    Integrable (fun ω => finiteMoment Λ W ω t) disorder := by
  unfold finiteMoment
  exact (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (integrable_finiteCorr Λ W i j t).const_mul _).div_const _

private theorem integral_finiteMoment_eq (Λ : Finset ℤ) (W t : ℝ) :
    (∫ ω, finiteMoment Λ W ω t ∂disorder) =
      (∑ j ∈ Λ, ∑ i ∈ Λ, ((i : ℝ)-j)^2 *
        ∫ ω, finiteCorr Λ W ω i j t ∂disorder) / (Λ.card : ℝ) := by
  have h (i j : ℤ) :
      Integrable (fun ω => ((i : ℝ)-j)^2 * finiteCorr Λ W ω i j t) disorder :=
    (integrable_finiteCorr _ _ _ _ _).const_mul _
  unfold finiteMoment
  rw [integral_div, integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => h i j),
    Finset.sum_comm (s := Λ) (t := Λ) (f := fun j i => ((i : ℝ)-j)^2 *
      ∫ ω, finiteCorr Λ W ω i j t ∂disorder)]
  congr 1
  exact sum_congr rfl fun i _ => by
    rw [integral_finsetSum _ (fun j _ => h i j)]
    exact sum_congr rfl fun j _ => integral_const_mul _ _

private theorem integral_finiteCorr_zero {Λ : Finset ℤ} {i : ℤ} (hi : i ∉ Λ)
    (W : ℝ) (j : ℤ) (t : ℝ) : (∫ ω, finiteCorr Λ W ω i j t ∂disorder) = 0 := by
  simp [finiteCorr, Z, hi, normalizedTrace]

/-- Group the finite sum by the displacement between sites. -/
theorem integral_finiteMoment_tsum (Λ : Finset ℤ) (W t : ℝ) :
    (∫ ω, finiteMoment Λ W ω t ∂disorder) =
      ∑' r : ℤ, (r : ℝ)^2 * pairMean Λ W r t := by
  let S := Λ.biUnion fun j => Λ.image (j - ·)
  have hs (j : ℤ) (hj : j ∈ Λ) : Λ.image (j - ·) ⊆ S :=
    fun _ hr => mem_biUnion.mpr ⟨j,hj,hr⟩
  have hz (j r : ℤ) (hr : r ∉ Λ.image (j - ·)) :
      (∫ ω, finiteCorr Λ W ω (j-r) j t ∂disorder) = 0 :=
    integral_finiteCorr_zero (fun hi => hr (mem_image.mpr ⟨j-r, hi, sub_sub_cancel j r⟩)) _ _ _
  rw [integral_finiteMoment_eq, tsum_eq_sum (s := S)]
  · simp only [pairMean, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm (s := S) (t := Λ)]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rw [← sum_subset (hs j hj) (fun r _ hr => by rw [hz j r hr, mul_zero]),
      Finset.sum_image (sub_right_injective (b := j)).injOn]
    exact sum_congr rfl fun i _ => by
      rw [sub_sub_cancel, Int.cast_sub, sub_sq_comm]
  · intro r hr
    have he (j : ℤ) (hj : j ∈ Λ) := hz j r (fun h => hr (hs j hj h))
    rw [pairMean, sum_eq_zero he, zero_div, mul_zero]

/-- The signed second moment on the infinite line is the limit of the
mean squared displacements per site in finite open chains. -/
theorem moment_tendsto (W t : ℝ) :
    Tendsto (fun n => ∫ ω, finiteMoment (box n) W ω t ∂disorder) atTop
      (𝓝 (∑' r : ℤ, (r : ℝ)^2 * spinProfile W r t)) := by
  simp_rw [integral_finiteMoment_tsum]
  refine tendsto_tsum_of_dominated_convergence (summable_geometric_moment t)
    (fun r => (pairMean_tendsto W r t).const_mul _) (Eventually.of_forall fun n r => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (pairMean_decay n W r t) (sq_nonneg _)

end Mbl.Heisenberg
