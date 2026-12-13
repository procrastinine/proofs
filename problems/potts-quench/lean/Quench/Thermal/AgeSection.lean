module

public import Quench.Thermal.ConeTransform
public import Quench.Thermal.Integral

/-!
# The thermal response as an integral over ages

At each positive delay rescale the spatial slice to the interval from
−1 to 1. The resulting formula is useful both near zero, where the
integrand has a power law, and at large delay, where it decays
exponentially.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Real
namespace Quench.Thermal

variable {x u v r t T κ b y : ℝ}


theorem section_rescale (x κ : ℝ) (hu : 0 < u) :
    sectionMode x κ u = u * ∫ v in Ioo (-1:ℝ) 1,
      cos ((κ*u)*v) * (2*(cosh u - cosh (u*v)))^(-x) := by
  have h := intervalIntegral.smul_integral_comp_mul_left
    (a := -1) (b := 1) (fun r => cos (κ*r) / (2*(cosh u-cosh r))^x) u
  rw [smul_eq_mul,mul_one,mul_neg_one,intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_of_le (by linarith),integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo] at h
  refine h.symm.trans (congrArg (u * ·) (setIntegral_congr_fun measurableSet_Ioo ?_))
  intro v hv
  have h₁ := (side_pos hv).trans_le (short_denom hu hv)
  rw [lt_div_iff₀ (sq_pos_of_pos hu),zero_mul] at h₁
  dsimp only
  rw [rpow_neg h₁.le,mul_assoc κ,div_eq_mul_inv]

theorem section_short (x κ : ℝ) (hu : 0 < u) :
    sectionMode x κ u = u^(1-2*x) * coneTransform (coneShort x u) (κ*u) := by
  rw [section_rescale x κ hu,coneTransform,show 1-2*x=1+(-2*x) by ring,
    rpow_add hu,rpow_one,mul_assoc,← integral_const_mul (u^(-2*x))]
  refine congrArg (u * ·) (setIntegral_congr_fun measurableSet_Ioo ?_)
  intro v hv
  dsimp only
  rw [short_identity x hu hv,mul_left_comm]

theorem section_long (x κ : ℝ) (hu : 0 < u) :
    sectionMode x κ u = u * exp (-x*u) * coneTransform (coneLong x u) (κ*u) := by
  rw [section_rescale x κ hu,coneTransform,mul_assoc u,← integral_const_mul (exp _)]
  refine congrArg (u * ·) (setIntegral_congr_fun measurableSet_Ioo ?_)
  intro v hv
  dsimp only
  rw [long_identity x hu hv,mul_left_comm]

theorem section_pos (hx : 0 < x) (hx' : x < 1) (hu : 0 < u) :
    0 < sectionMode x 0 u := by
  rw [section_short x 0 hu,zero_mul]
  exact mul_pos (by positivity) (short_transform_pos hx hx' hu)

theorem section_bound (hx : 0 < x) (hx' : x < 1) (hu : 0 < u) (κ : ℝ) :
    ‖sectionMode x κ u‖ ≤ sectionMode x 0 u := by
  rw [section_short x κ hu,section_short x 0 hu,zero_mul,norm_mul,norm_of_nonneg (by positivity :
    0 ≤ u^(1-2*x))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hi : IntegrableOn (coneShort x u) (Ioo (-1:ℝ) 1) := by
    refine (coneWeight_integrable hx').mono' ((show Measurable (coneShort x u) by unfold coneShort;fun_prop).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    rw [norm_of_nonneg (short_pos x hu hv).le]
    exact short_bound hx hu hv
  simp only [coneTransform,zero_mul,cos_zero,one_mul]
  refine norm_integral_le_of_norm_le hi ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
  rw [norm_mul,norm_of_nonneg (short_pos x hu hv).le]
  exact mul_le_of_le_one_left (short_pos x hu hv).le (abs_cos_le_one _)

theorem coneTransform_measurable {g : ℝ → ℝ → ℝ} {b : ℝ → ℝ}
    (hg : Measurable (Function.uncurry g)) (hb : Measurable b) :
    Measurable (fun t => coneTransform (g t) (b t)) := by
  have h : StronglyMeasurable (fun p : ℝ × ℝ => cos (b p.1 * p.2) * g p.1 p.2) :=
    (((hb.comp measurable_fst).mul measurable_snd).cos.mul hg).stronglyMeasurable
  exact (h.integral_prod_right' (ν := volume.restrict (Ioo (-1:ℝ) 1))).measurable

theorem section_measurable (x κ : ℝ) : Measurable (sectionMode x κ) := by
  have he : sectionMode x κ = fun u => (Ioi (0:ℝ)).indicator
      (fun u => u^(1-2*x)*coneTransform (coneShort x u) (κ*u)) u := by
    funext u
    rcases lt_or_ge 0 u with hu|hu
    · rw [indicator_of_mem (mem_Ioi.mpr hu),section_short x κ hu]
    rw [indicator_of_notMem (show u ∉ Ioi 0 from not_lt.mpr hu),sectionMode,
      Ioo_eq_empty_of_le (by linarith)]
    simp
  rw [he]
  exact (Measurable.mul (by fun_prop)
    (coneTransform_measurable (by unfold Function.uncurry coneShort;fun_prop)
      (by fun_prop))).indicator measurableSet_Ioi

theorem section_integrable (hx : 0 < x) (hx' : x < 1) (κ : ℝ) :
    IntegrableOn (sectionMode x κ) (Ioi 0) := by
  have hi : IntegrableOn (sectionMode x 0) (Ioi 0) := by
    by_contra hh
    have h := profile_integral hx hx' 0 0
    rw [profile_origin hx hx',abs_zero,integral_undef hh,mul_zero] at h
    exact one_ne_zero h
  exact hi.mono' (section_measurable x κ).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ hu => section_bound hx hx' hu κ)

theorem profile_difference (hx : 0 < x) (hx' : x < 1) (κ : ℝ) (ht : 0 ≤ t) (hT : t ≤ T) :
    profile x (κ,t) - profile x (κ,T) =
      2/mass x^2 * ∫ u in t..T, sectionMode x κ u := by
  rw [profile_integral hx hx',profile_integral hx hx',abs_of_nonneg ht,
    abs_of_nonneg (ht.trans hT),← mul_sub,intervalIntegral.integral_Ioi_sub_Ioi
      ((section_integrable hx hx' κ).mono_set (Ioi_subset_Ioi ht)) hT]

theorem uniform_strict (hx : 0 < x) (hx' : x < 1) :
    StrictAntiOn (fun t => profile x (0,t)) (Ici 0) := by
  intro t ht T _ hT
  apply sub_pos.mp
  rw [profile_difference hx hx' 0 ht hT.le]
  refine mul_pos (div_pos zero_lt_two (sq_pos_of_pos (mass_pos hx hx')))
    (intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun v hv =>
      section_pos hx hx' (lt_of_le_of_lt ht hv.1)) hT)
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr
    ((section_integrable hx hx' 0).mono_set fun _ hv => lt_of_le_of_lt ht hv.1)

end Quench.Thermal
end
