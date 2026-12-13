module

public import Quench.Thermal.AgeSection
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Late response at the momentum resolution of the thermal cone

The total delay just above the age contributes on a bounded scale.
The asymptotic law separates the exponential tail from the uniform
distribution of the rescaled displacement.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Real
namespace Quench.Thermal

variable {x u v r t T κ b y : ℝ}


theorem translate_tail (g : ℝ → ℝ) (t : ℝ) :
    (∫ u in Ioi t, g u) = ∫ s in Ioi (0:ℝ), g (t+s) := by
  have he : (fun s : ℝ => t+s) '' (Ioi 0) = Ioi t := by
    ext u
    constructor
    · rintro ⟨s,hs,rfl⟩
      exact lt_add_of_pos_right t hs
    intro hu
    exact ⟨u-t,sub_pos.mpr hu,add_sub_cancel _ _⟩
  have hd (s : ℝ) (_ : s ∈ Ioi 0) :
      HasDerivWithinAt (fun y => t+y) 1 (Ioi 0) s :=
    ((hasDerivAt_id' s).const_add t).hasDerivWithinAt
  rw [← he,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd
    (fun _ _ _ _ hh => add_left_cancel hh)]
  simp

def lateIntegrand (x κ t s : ℝ) :=
  (1+s/t) * exp (-x*s) * coneTransform (coneLong x (t+s)) (κ*(t+s))

theorem late_scaled (hx : 0 < x) (hx' : x < 1) (κ : ℝ) (ht : 0 < t) :
    profile x (κ,t) / (t * exp (-x*t)) =
      2/mass x^2 * ∫ s in Ioi (0:ℝ), lateIntegrand x κ t s := by
  rw [profile_integral hx hx',abs_of_pos ht,translate_tail,mul_div_assoc,← integral_div]
  refine congrArg (2/mass x^2 * ·) (setIntegral_congr_fun measurableSet_Ioi ?_)
  intro s hs
  dsimp only
  rw [section_long x κ (add_pos ht hs),lateIntegrand,mul_add (-x),exp_add]
  field_simp

theorem late_measurable (x κ t : ℝ) : Measurable (lateIntegrand x κ t) :=
  Measurable.mul (by fun_prop) (coneTransform_measurable
    (by unfold Function.uncurry coneLong; fun_prop) (by fun_prop))

def lateBound (x s : ℝ) := (1+s)*exp (-x*s) * (exp x * coneBeta x)

theorem late_dominated (hx : 0 < x) (hx' : x < 1) (κ : ℝ) (ht : 1 ≤ t)
    {s : ℝ} (hs : 0 < s) : ‖lateIntegrand x κ t s‖ ≤ lateBound x s := by
  have ht' := zero_lt_one.trans_le ht
  rw [lateIntegrand,norm_mul,norm_of_nonneg (by positivity : 0 ≤ (1+s/t) * exp (-x*s)),
    lateBound]
  exact mul_le_mul (mul_le_mul_of_nonneg_right
    (add_le_add_right (div_le_self hs.le ht) _) (exp_pos _).le)
    (long_transform_bound hx hx' (by linarith) _) (norm_nonneg _) (by positivity)

theorem late_integrable (hx : 0 < x) : IntegrableOn (lateBound x) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow
    (s := 1) (by norm_num) (p := 1) one_pos hx
  have hi := ((decay_integrable hx 0).add h).mul_const (exp x * coneBeta x)
  exact hi.congr (.of_forall fun r => by simp [lateBound,decay,add_mul])

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {U K : ι → ℝ}

theorem late_pointwise (hx : 0 < x) (hx' : x < 1) (ht : Tendsto U l atTop)
    (hk : Tendsto (fun i => K i * U i) l (𝓝 b)) (s : ℝ) :
    Tendsto (fun i => lateIntegrand x (K i) (U i) s) l (𝓝 (exp (-x*s) * (2*sinc b))) := by
  have hu := tendsto_const_nhds.div_atTop (a := s) ht
  have h₁ := (tendsto_const_nhds (x := (1:ℝ))).add hu
  rw [add_zero] at h₁
  have h₂ : Tendsto (fun i => K i * (U i+s)) l (𝓝 b) := by
    have h := hk.mul h₁
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hi
    field_simp
  have ht' : Tendsto (fun i => U i+s) l atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [ht.eventually (eventually_ge_atTop (b-s))] with i hi
    linarith
  have h₃ := long_transform hx hx' ht' h₂
  simpa only [lateIntegrand,one_mul] using (h₁.mul_const (exp (-x*s))).mul h₃

/-- The late prefactor has a sinc dependence on the limiting product
of momentum and age. -/
theorem profile_late_scale (hx : 0 < x) (hx' : x < 1) (ht : Tendsto U l atTop)
    (hk : Tendsto (fun i => K i * U i) l (𝓝 b)) :
    Tendsto (fun i => profile x (K i,U i) / (U i * exp (-x*U i))) l
      (𝓝 (4*sinc b / (x * mass x^2))) := by
  have hd : Tendsto (fun i => ∫ s in Ioi (0:ℝ), lateIntegrand x (K i) (U i) s) l
      (𝓝 (∫ s in Ioi (0:ℝ), decay x s * (2*sinc b))) := by
    refine tendsto_integral_filter_of_dominated_convergence (lateBound x)
      (.of_forall fun _ => (late_measurable _ _ _).aestronglyMeasurable) ?_
      (late_integrable hx) (ae_of_all _ (late_pointwise hx hx' ht hk))
    filter_upwards [ht.eventually (eventually_ge_atTop 1)] with i hi
    exact (ae_restrict_mem measurableSet_Ioi).mono fun s hs => late_dominated hx hx' _ hi hs
  rw [integral_mul_const,decay_integral hx,show decay x 0=1 by simp [decay]] at hd
  have h := hd.const_mul (2/mass x^2)
  rw [show 2/mass x^2 * (1/x * (2*sinc b)) = 4*sinc b / (x * mass x^2) by
    rw [div_mul_eq_div_div];ring] at h
  exact h.congr' ((ht.eventually (eventually_gt_atTop 0)).mono fun i hi =>
    (late_scaled hx hx' (K i) hi).symm)

theorem profile_late (hx : 0 < x) (hx' : x < 1) :
    Tendsto (fun t => profile x (0,t) / (t * exp (-x*t))) atTop
      (𝓝 (4 / (x * mass x^2))) := by
  simpa only [sinc_zero,mul_one,id_eq] using
    (profile_late_scale (K := fun _ => 0) (b := 0) hx hx' tendsto_id
      (by simp))

end Quench.Thermal
end
