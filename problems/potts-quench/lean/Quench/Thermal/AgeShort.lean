module

public import Quench.Thermal.AgeSection

/-!
# Universal onset of the thermal spin loss

The magnetization lost by age T comes from delays below T.
Rescaling delay and displacement exposes the short-distance power
even when the momentum varies on the inverse age scale.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Real
namespace Quench.Thermal

variable {x u v r t T κ b y : ℝ}


/-- The coefficient for a limiting value b of momentum times age. -/
def onset (x b : ℝ) := 2/mass x^2 * ∫ s in Ioo (0:ℝ) 1,
  s^(1-2*x) * coneTransform (coneWeight x) (b*s)

theorem onset_zero (hx : x < 1) :
    onset x 0 = 2*coneBeta x / (mass x^2 * (2-2*x)) := by
  have h : 0 < 1-2*x+1 := by linarith
  simp only [onset,zero_mul,transform_zero hx,integral_mul_const]
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by linarith)),one_rpow,zero_rpow h.ne',sub_zero,
    show 1-2*x+1=2-2*x by ring,div_mul_eq_div_div]
  ring

theorem onset_positive (hx : 0 < x) (hx' : x < 1) : 0 < onset x 0 := by
  rw [onset_zero hx']
  exact div_pos (mul_pos zero_lt_two (coneBeta_pos hx'))
    (mul_pos (sq_pos_of_pos (mass_pos hx hx')) (by linarith))

theorem loss_scaled (hx : 0 < x) (hx' : x < 1) (κ : ℝ) (ht : 0 < t) :
    (profile x (κ,0) - profile x (κ,t)) / t^(2-2*x) =
      2/mass x^2 * ∫ s in Ioo (0:ℝ) 1,
        s^(1-2*x) * coneTransform (coneShort x (t*s)) ((κ*t)*s) := by
  have h := intervalIntegral.smul_integral_comp_mul_left
    (a := 0) (b := 1) (sectionMode x κ) t
  rw [smul_eq_mul,mul_one,mul_zero,intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo] at h
  rw [profile_difference hx hx' κ le_rfl ht.le,← h,mul_div_assoc,← integral_const_mul t,
    ← integral_div]
  refine congrArg (2/mass x^2 * ·) (setIntegral_congr_fun measurableSet_Ioo ?_)
  intro s hs
  have hp := hs.1
  dsimp only
  rw [section_short x κ (mul_pos ht hp),mul_rpow ht.le hp.le,mul_assoc κ,
    show 2-2*x=1+(1-2*x) by ring,rpow_add ht,rpow_one]
  field_simp

theorem onset_integrable (hx : x < 1) :
    IntegrableOn (fun s : ℝ => s^(1-2*x) * coneBeta x) (Ioo (0:ℝ) 1) := by
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 1-2*x)).mul_const _)

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {U K : ι → ℝ}

theorem profile_onset (hx : 0 < x) (hx' : x < 1) (ht : Tendsto U l (𝓝[>] 0))
    (hk : Tendsto (fun i => K i * U i) l (𝓝 b)) :
    Tendsto (fun i => (profile x (K i,0) - profile x (K i,U i)) / (U i)^(2-2*x)) l
      (𝓝 (onset x b)) := by
  let F (i : ι) (s : ℝ) := s^(1-2*x) * coneTransform (coneShort x (U i*s)) ((K i*U i)*s)
  have ht₀ : ∀ᶠ i in l, 0 < U i := ht.eventually self_mem_nhdsWithin
  have hF (i : ι) : Measurable (F i) :=
    Measurable.mul (by fun_prop) (coneTransform_measurable
      (by unfold Function.uncurry coneShort;fun_prop) (by fun_prop))
  have hb : ∀ᶠ i in l, ∀ᵐ s ∂volume.restrict (Ioo (0:ℝ) 1),
      ‖F i s‖ ≤ s^(1-2*x) * coneBeta x := by
    filter_upwards [ht₀] with i hi
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hp := hs.1
    dsimp only [F]
    rw [norm_mul,norm_of_nonneg (show 0 ≤ s^(1-2*x) by positivity)]
    exact mul_le_mul_of_nonneg_left (short_transform_bound hx hx' (mul_pos hi hp) _) (by positivity)
  have hd : Tendsto (fun i => ∫ s in Ioo (0:ℝ) 1, F i s) l
      (𝓝 (∫ s in Ioo (0:ℝ) 1, s^(1-2*x) * coneTransform (coneWeight x) (b*s))) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (.of_forall fun i => (hF i).aestronglyMeasurable) hb (onset_integrable hx') ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have ht' : Tendsto (fun i => U i*s) l (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,ht₀.mono fun i hi => mul_pos hi hs.1⟩
      simpa only [zero_mul] using (tendsto_nhdsWithin_iff.mp ht).1.mul_const s
    exact (short_transform hx hx' ht' (hk.mul_const s)).const_mul _
  exact (hd.const_mul (2/mass x^2)).congr'
    (ht₀.mono fun _ ht' => (loss_scaled hx hx' _ ht').symm)

/-- At fixed momentum the coefficient is independent of the mode,
including the uniform field. -/
theorem profile_early (hx : 0 < x) (hx' : x < 1) (κ : ℝ) :
    Tendsto (fun t => (profile x (κ,0)-profile x (κ,t))/t^(2-2*x)) (𝓝[>] 0)
      (𝓝 (2*coneBeta x / (mass x^2 * (2-2*x)))) := by
  rw [← onset_zero hx']
  refine profile_onset (K := fun _ => κ) hx hx' tendsto_id ?_
  simpa only [mul_zero,id_eq] using
    ((tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).const_mul κ)

end Quench.Thermal
end
