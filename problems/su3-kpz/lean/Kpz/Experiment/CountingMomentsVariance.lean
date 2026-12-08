import Kpz.Experiment.CountingMoments
import Kpz.Experiment.CountingMomentsLimit
import Kpz.Experiment.TransferLaw
import Mathlib.Probability.Moments.Variance

/-! Variance and finite fourth moment of the infinite-volume projective transfer law. -/
noncomputable section
open Matrix Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace Kpz.Experiment

open Kpz.CurrentBound Kpz.Setting
open Kpz.Lax
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

/-- The total transferred charge in the weak limit has a finite fourth moment at fixed time. -/
theorem transferLaw_fourth (hH : qᴴ=q) (h0 : q≠0) (htr : trace q=0) (t : ℝ) (ht : 0 ≤ t) :
    let μ := (transferLaw hH h0 htr t ht : Measure ℝ)
    Integrable (fun j : ℝ => j^4) μ ∧
      ∫ j, j^4 ∂μ ≤ ((4*‖q‖^2+8*‖q‖^2*|t|)*|t|)^2 := by
  exact weak_limit_moment_bound (finiteTransfer_tendsto hH h0 htr t ht)
    (f := fun j : ℝ => j^4) (continuous_id.pow 4) (fun x => by positivity)
    (fun n => integrable_finiteTransferLaw hH t n _) (finiteTransferLaw_fourth_le hH t)

/-- The infinite-volume measurement is centered and its mean exists as a Lebesgue integral. -/
theorem transferLaw_mean (hH : qᴴ=q) (h0 : q≠0) (htr : trace q=0) (t : ℝ) (ht : 0 ≤ t) :
    let μ := (transferLaw hH h0 htr t ht : Measure ℝ)
    Integrable (fun j : ℝ => j) μ ∧ ∫ j : ℝ, j ∂μ = 0 := by
  obtain ⟨B,hB⟩ := (finiteTransferLaw_second_limit hH h0 htr t).bddAbove_range
  obtain ⟨hi,hl⟩ := weak_integral_of_square (finiteTransfer_tendsto hH h0 htr t ht) continuous_id
    (fun n => integrable_finiteTransferLaw hH t n (fun j => j^2))
    (C:=B) (fun n => hB (Set.mem_range_self n))
  refine ⟨hi,tendsto_nhds_unique hl ?_⟩
  change Tendsto (fun n => ∫ j : ℝ, j ∂finiteTransferLaw hH n t) atTop (𝓝 0)
  simpa only [finiteTransferLaw_centered] using (tendsto_const_nhds (x:=(0:ℝ)) (f:=atTop (α:=ℕ)))

/-- The second moment of the infinite chain equals the weighted spin correlation. -/
theorem transferLaw_second (hH : qᴴ=q) (h0 : q≠0) (htr : trace q=0) (t : ℝ) (ht : 0 ≤ t) :
    let μ := (transferLaw hH h0 htr t ht : Measure ℝ)
    Integrable (fun j : ℝ => j^2) μ ∧
      ∫ j : ℝ, j^2 ∂μ = chi q * ∑' x : ℤ, |(x:ℝ)| * ct q t x := by
  have he (x : ℝ) : (x^2)^2=x^4 := by ring
  obtain ⟨hi,hl⟩ := weak_integral_of_square (finiteTransfer_tendsto hH h0 htr t ht)
    (f := fun j : ℝ => j^2) (continuous_id.pow 2) (fun n => integrable_finiteTransferLaw hH t n _)
    (C := ((4*‖q‖^2+8*‖q‖^2*|t|)*|t|)^2)
    (fun n => by change (∫ x : ℝ, (x^2)^2 ∂finiteTransferLaw hH n t) ≤ _
                 simpa only [he] using finiteTransferLaw_fourth_le hH t n)
  exact ⟨hi,tendsto_nhds_unique hl (finiteTransferLaw_second_limit hH h0 htr t)⟩

/-- The variance of the two-projective-measurement weak limit is the exact single-cut
current variance, expressed in terms of the spin two-point function. -/
theorem transferLaw_variance (hH : qᴴ=q) (h0 : q≠0) (htr : trace q=0) (t : ℝ) (ht : 0 ≤ t) :
    ProbabilityTheory.variance (fun j : ℝ => j) (transferLaw hH h0 htr t ht : Measure ℝ) =
      chi q * ∑' x : ℤ, |(x:ℝ)| * ct q t x := by
  exact (ProbabilityTheory.variance_of_integral_eq_zero (X := fun j : ℝ => j)
    measurable_id.aemeasurable (transferLaw_mean hH h0 htr t ht).2).trans
    (transferLaw_second hH h0 htr t ht).2

end Kpz.Experiment
