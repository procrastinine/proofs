import Kpz.Profile.ScatterGaugeWeights
import Kpz.Profile.ScatterGaugeInvariantMean

/-!
# Polarization of a family of distances

For coefficients with zero sum, the covariance of two tests can be
computed from their pairwise variogram. The uniform error of any
approximation to that variogram is multiplied only by the two total
variations.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Matrix MeasureTheory Kpz.CurrentBound Kpz.LaxFamily
open scoped ComplexConjugate Matrix.Norms.L2Operator
namespace Kpz.Profile.Gauge
open Scatter Cut

variable {n d : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {X Y q : Matrix (Fin d) (Fin d) ℂ}

variable {α β : Type} [Fintype α] [Fintype β] {u : α → ℝ} {v : β → ℝ}

def polarized (u : α → ℝ) (v : β → ℝ) (f : α → β → ℝ) :=
  -(∑ i, u i * ∑ j, v j * f i j)/2

lemma scalar_polarized (hu : ∑ i, u i = 0) (hv : ∑ j, v j = 0) (X : α → ℝ) (Y : β → ℝ) :
    polarized u v (fun i j => (X i - Y j)^2) = (mix u X) * (mix v Y) := by
  have h (i : α) :
      (∑ j, v j * (X i - Y j)^2) =
        (∑ j, v j * (Y j)^2) - 2 * X i * (∑ j, v j * Y j) := by
    calc
      _ = (∑ j, v j * X i^2) + (∑ j, v j * (Y j)^2) - 2 * X i * (∑ j, v j * Y j) := by
        rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ = _ := by rw [← Finset.sum_mul,hv,zero_mul,zero_add]
  have hs : (∑ i, u i * (2 * X i * (∑ j, v j * Y j))) =
      2*(∑ i, u i * X i) * (∑ j, v j * Y j) := by
    rw [Finset.mul_sum _ _ (2:ℝ),Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [polarized,h,mul_sub,Finset.sum_sub_distrib,hs,mix,smul_eq_mul]
  rw [← Finset.sum_mul,hu]
  ring

lemma polarized_stability {C : ℝ} {f g : α → β → ℝ}
    (h : ∀ i j, |f i j - g i j| ≤ C) :
    |polarized u v f - polarized u v g| ≤ (∑ i, |u i|)*(∑ j, |v j|)*C/2 := by
  have he : polarized u v f - polarized u v g =
      -(∑ i, u i * ∑ j, v j * (f i j - g i j))/2 := by
    simp only [polarized,mul_sub,Finset.sum_sub_distrib]
    ring
  rw [he,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  rw [mul_assoc,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h i j) (abs_nonneg _)

variable {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω] [CompactSpace Ω]
  [OpensMeasurableSpace Ω] [SecondCountableTopology Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma scalar_covariance (hu : ∑ i, u i = 0) (hv : ∑ j, v j = 0)
    {X : Ω → α → ℝ} {Y : Ω → β → ℝ}
    (hx : Continuous X) (hy : Continuous Y) :
    (∫ p, (mix u (X p)) * (mix v (Y p)) ∂μ) =
      polarized u v (fun i j => ∫ p, (X p i - Y p j)^2 ∂μ) := by
  have hi (i : α) (j : β) : Integrable (fun p => v j * (X p i - Y p j)^2) μ :=
    Coherent.integrable_cont (continuous_const.mul
      ((((continuous_apply i).comp hx).sub ((continuous_apply j).comp hy)).pow 2))
  have hj (i : α) : Integrable (fun p =>
      u i * ∑ j, v j * (X p i - Y p j)^2) μ :=
    (integrable_finsetSum _ (fun j _ => hi i j)).const_mul _
  simp_rw [← scalar_polarized hu hv,polarized]
  rw [integral_div,integral_neg,integral_finsetSum _ fun i _ => hj i]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul,integral_finsetSum _ (fun j _ => hi i j)]
  simp_rw [integral_const_mul]

end Kpz.Profile.Gauge
