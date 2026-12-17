import Kpz.ModeExclusion.Dilation

/-!
# Sublinear broadening of a stationary spin block

No positivity of the spin profile or comparison to the KPZ curve is
needed. An expanding but sublinear convolution scale implies that
the ballistic spatial pulse changes negligibly in mean square, while
the pairing against the squared spin covariance tends to zero.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion



structure SpinScale (C : Kernel) (f D : ℝ → ℝ) : Prop where
  weight : Measurable f
  finite : Integrable f
  mass : (∫ y, f y) = 1
  grows : Tendsto D atTop atTop
  sublinear : Tendsto (fun t => D t / t) atTop (𝓝 0)
  covariance : ∀ t, 0 < t → ∀ x, C t x = ∫ y, f y * C 0 (x-D t*y)

structure BoundedSpin (C : Kernel) (r M : ℝ) : Prop where
  measured : ∀ t, 0 ≤ t → Measurable (C t)
  bound : ∀ t, 0 ≤ t → ∀ x, |C t x| ≤ M
  outside : ∀ x, r ≤ |x| → C 0 x = 0

lemma overlap_bound (x : ℝ) : ‖overlap x‖ ≤ 1 := by
  rw [overlap,Real.norm_of_nonneg (le_max_right _ _)]
  exact max_le (sub_le_self _ (abs_nonneg _)) zero_le_one

variable {C : Kernel} {f D : ℝ → ℝ} {r M c : ℝ}

lemma BoundedSpin.integrable (h : BoundedSpin C r M) : Integrable (C 0) := by
  have hi : IntegrableOn (C 0) (Set.Icc (-r) r) := by
    refine Integrable.of_bound (h.measured 0 le_rfl).aestronglyMeasurable M ?_
    exact Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact h.bound _ le_rfl _
  refine (hi.integrable_indicator measurableSet_Icc).congr ?_
  exact Eventually.of_forall fun x => by
      by_cases hx : x ∈ Set.Icc (-r) r
      · exact Set.indicator_of_mem hx _
      · rw [Set.indicator_of_notMem hx,h.outside _ (le_of_not_ge (mt abs_le.mp hx))]

theorem BoundedSpin.static (h : BoundedSpin C r M) :
    Tendsto (fun t => flat.sample 0 t (C 0)) atTop (𝓝 (∫ x, C 0 x)) := by
  have he : Tendsto (fun t => ∫ x, overlap ((x-0)/t)*C 0 x) atTop (𝓝 (∫ x, C 0 x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖C 0 x‖)
      (Eventually.of_forall fun t => ((overlap_continuous.measurable.comp
        (show Measurable (fun x : ℝ => (x-0)/t) by fun_prop)).mul
        (h.measured _ le_rfl)).aestronglyMeasurable) ?_ h.integrable.norm ?_
    · exact Eventually.of_forall fun _ => Eventually.of_forall fun x => by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (overlap_bound _)
    · refine Eventually.of_forall fun x => ?_
      have ht : Tendsto (fun t : ℝ => (x-0)/t) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa [overlap] using
        ((overlap_continuous.tendsto (0:ℝ)).comp ht).mul_const (C 0 x)
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact (flat_sample ht 0 (h.measured _ le_rfl) h.integrable (h.bound _ le_rfl)).symm

namespace SpinScale

variable (h : SpinScale C f D) (hr : BoundedSpin C r M)
include h hr

lemma profile : Profile f (C 0) :=
  ⟨h.weight,h.finite,h.mass,hr.measured _ le_rfl,hr.integrable⟩

/-- At a moving point only one profile coordinate could contribute
in the limit. A Lebesgue density gives it weight zero. -/
theorem moving (x y : ℝ) :
    Tendsto (fun t => C t (x+D t*y)) atTop (𝓝 0) := by
  have h₀ : Tendsto (fun t => ∫ u, f u * C 0 (x+D t*y-D t*u))
      atTop (𝓝 (∫ _ : ℝ, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u => ‖f u‖ * M)
      (Eventually.of_forall fun t => (h.weight.mul ((hr.measured _ le_rfl).comp
        (show Measurable (fun u => x+D t*y-D t*u) by fun_prop))).aestronglyMeasurable)
      ?_ (h.finite.norm.mul_const M) ?_
    · exact Eventually.of_forall fun t => Eventually.of_forall fun u => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (by rw [Real.norm_eq_abs];exact hr.bound _ le_rfl _)
          (norm_nonneg _)
    · have hu : ∀ᵐ u : ℝ, u ≠ y := ae_iff.mpr (by simp)
      filter_upwards [hu] with u hu
      have hp : 0 < |y-u| := abs_pos.mpr (sub_ne_zero.mpr hu.symm)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h.grows.eventually (eventually_ge_atTop ((r+|x|)/|y-u|)),
        h.grows.eventually (eventually_ge_atTop (0:ℝ))] with t ht ht'
      have e : r ≤ |x+D t*y-D t*u| := by
        have hs := abs_sub (x+D t*y-D t*u) x
        rw [show x+D t*y-D t*u-x = D t*(y-u) by ring,abs_mul,abs_of_nonneg ht'] at hs
        linarith [(div_le_iff₀ hp).mp ht]
      rw [hr.outside _ e,mul_zero]
  simp only [integral_zero] at h₀
  refine h₀.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact (h.covariance t ht _).symm

end SpinScale
end Kpz.ModeExclusion
