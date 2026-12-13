module

public import Squeezing.MixedGaussianIntegration

@[expose] public section

/-!
# Projection off the uniform field and the reduced operator

We average density operators with respect to the pushforward of the
product measure under subtraction of the global mean. Conservation of
charge makes this integral equal to the unprojected integral, even
though the projected rows are correlated.
-/

noncomputable section
namespace Squeezing.Mixed

open ChainOperators Exchange MeasureTheory
open scoped InnerProductSpace

variable {r N : ℕ} {ν : Measure ℝ} {g p : ℝ} {V : Op N}

theorem relative_continuous (r N : ℕ) : Continuous (relative (r:=r) (N:=N)) := by
  unfold relative shift center
  fun_prop

def projected (r N : ℕ) (ν : Measure ℝ) := (fieldLaw r N ν).map relative

instance projected_probability (r N : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (projected r N ν) where
  measure_univ := by
    rw [projected,Measure.map_apply (relative_continuous _ _).measurable MeasurableSet.univ,
      Set.preimage_univ,measure_univ]

theorem projected_zero (r N : ℕ) (ν : Measure ℝ) :
    ∀ᵐ u ∂projected r N ν, (∑ i, ∑ j, u i j) = 0 := by
  have hc : Continuous (fun u : Field r N => ∑ i, ∑ j, u i j) := by fun_prop
  rw [projected,ae_map_iff (relative_continuous _ _).measurable.aemeasurable
    (isClosed_eq hc continuous_const).measurableSet]
  exact Filter.Eventually.of_forall relative_sum

theorem rotation_sum (g : ℝ) (u : Row N) :
    rotation g u = ∑ i, phase g u i • projector (EuclideanSpace.single i 1) := by
  apply ContinuousLinearMap.ext
  intro v
  conv_lhs => rw [orthogonal_expansion v]
  simp only [rotation,map_sum,map_smul,diagonal_basis,sum_apply,smul_apply,
    projector_apply,EuclideanSpace.inner_single_left,map_one,one_mul]
  apply Finset.sum_congr rfl
  intro _ _
  rw [smul_comm]

@[fun_prop] theorem rotation_continuous (g : ℝ) (N : ℕ) :
    Continuous (rotation (N:=N) g) := by
  rw [show rotation (N:=N) g = _ from funext (fun u => rotation_sum g u)]
  unfold phase coupling
  fun_prop

theorem returned_continuous (i d : Fin r) (g : ℝ) (V A : Op N) :
    Continuous (fun u => evolve (returned i d g V u) A) := by
  have hu : Continuous (returned i d g V) := by
    exact (((rotation_continuous (-g) N).comp (continuous_apply d)).mul
      (continuous_const (y:=V))).mul ((rotation_continuous g N).comp (continuous_apply i))
  exact (hu.mul (continuous_const (y:=A))).mul
    (ContinuousLinearMap.adjoint.continuous.comp hu)

theorem returned_bound (i d : Fin r) (g : ℝ) (V : Op N) (u : Field r N) :
    ‖returned i d g V u‖ ≤ ‖V‖ := by
  have hn (t : ℝ) (x : Row N) : ‖rotation t x‖ ≤ 1 :=
    diagonal_norm _ _ zero_le_one (fun _ => (phase_norm _ _ _).le)
  rw [returned]
  apply (norm_mul_le _ _).trans
  apply (mul_le_of_le_one_right (norm_nonneg _) (hn _ _)).trans
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hn _ _))

theorem returned_integrable {m : Measure (Field r N)} [IsFiniteMeasure m]
    (i d : Fin r) (g : ℝ) (V A : Op N) :
    Integrable (fun u => evolve (returned i d g V u) A) m := by
  refine Integrable.of_bound (returned_continuous _ _ _ _ _).aestronglyMeasurable
    (‖V‖*‖A‖*‖V‖) (Filter.Eventually.of_forall fun u => ?_)
  have hv := returned_bound i d g V u
  rw [evolve]
  apply (norm_mul_le _ _).trans
  have hs : ‖star (returned i d g V u)‖ = ‖returned i d g V u‖ :=
    ContinuousLinearMap.adjoint.norm_map _
  rw [hs]
  exact mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hv
    (norm_nonneg _))) hv (norm_nonneg _) (by positivity)

theorem integrate_element {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω} {f : Ω → Op N}
    (hf : Integrable f m) (x y : Config N) :
    element (∫ u, f u ∂m) x y = ∫ u, element (f u) x y ∂m := by
  let ev := ContinuousLinearMap.apply ℂ (Space N) (EuclideanSpace.single y (1:ℂ))
  exact ((innerSL ℂ (EuclideanSpace.single x (1:ℂ))).comp ev).integral_comp_comm hf |>.symm

def marginal (ν : Measure ℝ) (i d : Fin r) (g : ℝ) (V A : Op N) :=
  ∫ u, evolve (returned i d g V u) A ∂projected r N ν

theorem remove_projection (hz : Commute V (jz N)) (i d : Fin r) (g : ℝ)
    (ν : Measure ℝ) (A : Op N) : marginal ν i d g V A =
      ∫ u, evolve (returned i d g V u) A ∂fieldLaw r N ν := by
  rw [marginal,projected,integral_map (relative_continuous _ _).measurable.aemeasurable
    (returned_continuous _ _ _ _ _).aestronglyMeasurable]
  simp only [relative_cancels hz]

theorem damping.projected_channel [IsProbabilityMeasure ν] (h : damping ν g p)
    (hz : Commute V (jz N)) {i d : Fin r} (hd : i ≠ d) (A : Op N) :
    marginal ν i d g V A = dephase p (evolve V (dephase p A)) := by
  rw [remove_projection hz]
  apply element_ext
  intro x y
  rw [integrate_element (returned_integrable _ _ _ _ _),h.full hd]

end Squeezing.Mixed
