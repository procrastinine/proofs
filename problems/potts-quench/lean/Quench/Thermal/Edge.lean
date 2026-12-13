module

public import Quench.Thermal.Strip

/-!
# Integrable bounds for the vertical contour

The possible singularity at height r is bounded by a translate of
the one-delay density on either side. The same bound works uniformly
up to the slit in the complex plane.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Complex
open scoped Real

namespace Quench.Thermal

variable {x r u : ℝ}

theorem shape_integral (hx : 0 < x) (hx' : x < 1) :
    (∫ y in Ioi (0:ℝ), shape x y) = mass x := by
  apply ofReal_injective
  rw [← integral_complex_ofReal,← beta_zero hx hx',← shape_transform]
  simp [damping]

theorem shape_integrable (hx : 0 < x) (hx' : x < 1) :
    IntegrableOn (shape x) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [shape_integral hx hx']
  exact (mass_pos hx hx').ne'

theorem shape_anti (hx : 0 < x) (hr : 0 < r) (hu : r ≤ u) :
    shape x u ≤ shape x r := by
  apply Real.rpow_le_rpow_of_nonpos (mul_pos zero_lt_two (Real.sinh_pos_iff.mpr (half_pos hr)))
    _ (neg_nonpos.mpr hx.le)
  exact mul_le_mul_of_nonneg_left (Real.sinh_le_sinh.mpr (by linarith)) zero_le_two

def edgeBound (x r u : ℝ) := shape x r * shape x |u-r|

theorem edgeBound_integrable (hx : 0 < x) (hx' : x < 1) (r : ℝ) :
    Integrable (edgeBound x r) := by
  let g := (Ioi (0:ℝ)).indicator (shape x)
  have hg : Integrable g := (integrable_indicator_iff measurableSet_Ioi).mpr (shape_integrable hx hx')
  have hh : Integrable (fun y : ℝ => shape x |y|) := by
    refine (hg.add hg.comp_neg).congr ?_
    have hz : ∀ᵐ y : ℝ, y ≠ 0 := by rw [ae_iff];simp
    filter_upwards [hz] with y hy
    rcases lt_or_gt_of_ne hy with h|h
    · simp [g,indicator,abs_of_neg h,h.not_gt,h]
    · simp [g,indicator,abs_of_pos h,h,h.not_gt]
  exact (hh.comp_sub_right r).const_mul _

private theorem edgeBound_right (hx : 0 < x) (hr : 0 < r) (hu : r < u) :
    |2 * (Real.cosh r - Real.cosh u)| ^ (-x) ≤ shape x r * shape x (u-r) := by
  have h := Real.cosh_strictMonoOn (mem_Ici.mpr hr.le) (mem_Ici.mpr (hr.trans hu).le) hu
  rw [abs_of_neg (mul_neg_of_pos_of_neg zero_lt_two (sub_neg.mpr h)),
    show -(2 * (Real.cosh r - Real.cosh u)) = 2*(Real.cosh u - Real.cosh r) by ring,
    ← shape_product x (q := (r,u)) (by simpa [abs_of_pos hr] using hu)]
  exact mul_le_mul_of_nonneg_right (shape_anti hx hr (by linarith))
    (shape_pos x (sub_pos.mpr hu)).le

theorem vertical_bound (hx : 0 < x) (hr : 0 < r) (m : ℕ) (θ : ℝ) (hu : 0 < u) (hne : u ≠ r) :
    ‖cylinderMode x r m (θ + u*I)‖ ≤ edgeBound x r u := by
  have him : ((θ:ℂ) + u*I).im = u := by simp
  have hn : Real.cosh ((θ:ℂ) + u*I).im ≠ Real.cosh r := by
    rw [him]
    exact fun h => hne (Real.cosh_strictMonoOn.injOn (mem_Ici.mpr hu.le) (mem_Ici.mpr hr.le) h)
  refine (cylinderMode_bound hx (by simpa [him] using hu.le) hn).trans ?_
  rw [him,edgeBound]
  rcases lt_or_gt_of_ne hne with h|h
  · have hc := Real.cosh_strictMonoOn (mem_Ici.mpr hu.le) (mem_Ici.mpr hr.le) h
    rw [abs_of_pos (mul_pos zero_lt_two (sub_pos.mpr hc)),abs_of_neg (sub_neg.mpr h),neg_sub,
      ← shape_product x (q := (u,r)) (by simpa [abs_of_pos hu] using h)]
    exact mul_le_mul_of_nonneg_right (shape_anti hx hr (by linarith))
      (shape_pos x (sub_pos.mpr h)).le
  · rw [abs_of_pos (sub_pos.mpr h)]
    exact edgeBound_right hx hr h

theorem vertical_bound_ae (hx : 0 < x) (hr : 0 < r) (m : ℕ) (θ : ℝ) :
    ∀ᵐ u : ℝ ∂volume.restrict (Ioi (0:ℝ)),
      ‖cylinderMode x r m (θ + u*I)‖ ≤ edgeBound x r u := by
  have hn : ∀ᵐ u : ℝ ∂volume.restrict (Ioi (0:ℝ)), u ≠ r := by rw [ae_iff];simp
  filter_upwards [ae_restrict_mem measurableSet_Ioi,hn] with u hu hn
  exact vertical_bound hx hr m θ hu hn

theorem vertical_integrable (hx : 0 < x) (hx' : x < 1) (hr : 0 < r) (m : ℕ) (θ : ℝ) :
    IntegrableOn (fun u : ℝ => cylinderMode x r m (θ + u*I)) (Ioi 0) := by
  refine ((edgeBound_integrable hx hx' r).integrableOn).mono' ?_ (vertical_bound_ae hx hr m θ)
  unfold cylinderMode base
  fun_prop

theorem cylinderMode_decay (hx : 0 < x) (r : ℝ) (m : ℕ) :
    Tendsto (cylinderMode x r m) (comap im atTop) (𝓝 0) := by
  have ht : Tendsto im (comap im atTop) atTop := tendsto_comap
  have hc : Tendsto (fun z => Real.cosh z.im) (comap im atTop) atTop := by
    apply tendsto_atTop_mono _ ((Real.tendsto_exp_atTop.comp ht).atTop_div_const zero_lt_two)
    intro z
    rw [Real.cosh_eq]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (Real.exp_pos _).le) zero_le_two
  have hu : Tendsto (fun z => |2 * (Real.cosh r - Real.cosh z.im)|) (comap im atTop) atTop := by
    rw [tendsto_atTop]
    intro a
    filter_upwards [hc.eventually (eventually_ge_atTop (Real.cosh r + a / 2))] with z hz
    exact (show a ≤ -(2 * (Real.cosh r - Real.cosh z.im)) by linarith).trans (neg_le_abs _)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ((tendsto_rpow_neg_atTop hx).comp hu)
  filter_upwards [ht.eventually (eventually_ge_atTop 0),
    hc.eventually (eventually_gt_atTop (Real.cosh r))] with z hz hc
  exact cylinderMode_bound hx hz hc.ne'

end Quench.Thermal
end
