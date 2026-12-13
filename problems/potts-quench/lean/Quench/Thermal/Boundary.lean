module

public import Quench.Thermal.Edge

/-!
# Boundary value on the slit

On the left vertical side the base approaches the real axis from above.
Past height r, its limiting argument is π. This accounts for the sine
factor in the discontinuity of the cylinder kernel.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Complex
open scoped Real

namespace Quench.Thermal

variable {x r u θ : ℝ}

theorem upper_power {ι : Type*} {l : Filter ι} {f : ι → ℂ} {a : ℝ} (ha : a ≠ 0)
    (hf : Tendsto f l (𝓝 (a:ℂ))) (hi : ∀ᶠ i in l, 0 ≤ (f i).im) (c : ℂ) :
    Tendsto (fun i => f i ^ c) l (𝓝 ((a:ℂ)^c)) := by
  have hn := ofReal_ne_zero.mpr ha
  have hl : Tendsto (fun i => log (f i)) l (𝓝 (log (a:ℂ))) := by
    rcases lt_or_gt_of_ne ha with h|h
    · have hm := tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
        (z := (a:ℂ)) h (ofReal_im _)
      rw [show log (a:ℂ) = ↑(Real.log ‖(a:ℂ)‖) + ↑(a:ℂ).arg * I by rfl,arg_ofReal_of_neg h]
      exact hm.comp (tendsto_nhdsWithin_iff.mpr ⟨hf,hi⟩)
    · exact (continuousAt_clog (x := (a:ℂ)) (Or.inl h)).tendsto.comp hf
  rw [cpow_def_of_ne_zero hn]
  refine (hl.mul_const c).cexp.congr' ?_
  filter_upwards [hf.eventually_ne hn] with i hi
  exact (cpow_def_of_ne_zero hi _).symm

theorem vertical_left (x r u : ℝ) (m : ℕ) :
    cylinderMode x r m (↑(0:ℝ) + u*I) =
      (decay m u : ℂ) * (↑(2 * (Real.cosh r - Real.cosh u)) : ℂ) ^ (↑(-x):ℂ) := by
  simp only [cylinderMode,base,ofReal_zero,zero_add,cos_mul_I,decay,mul_assoc,I_mul_I,
    mul_neg_one,ofReal_exp,ofReal_mul,ofReal_sub,ofReal_neg,ofReal_natCast,ofReal_cosh,ofReal_ofNat]
  ring_nf

theorem left_limit (x : ℝ) (m : ℕ) (hr : 0 < r) (hu : 0 < u) (hne : u ≠ r) :
    Tendsto (fun θ : ℝ => cylinderMode x r m (θ + u*I)) (𝓝[>] 0)
      (𝓝 (cylinderMode x r m (↑(0:ℝ) + u*I))) := by
  let a := 2 * (Real.cosh r - Real.cosh u)
  have ha : a ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr (fun h =>
    hne (Real.cosh_strictMonoOn.injOn (mem_Ici.mpr hu.le) (mem_Ici.mpr hr.le) h.symm)))
  let f (θ : ℝ) := base r (θ + u*I)
  have hf : Continuous f := by unfold f base;fun_prop
  have he : f 0 = (a:ℂ) := by simp [f,base,a,cos_mul_I]
  have ht : Tendsto f (𝓝[>] 0) (𝓝 (a:ℂ)) := he ▸ (hf.tendsto _).mono_left nhdsWithin_le_nhds
  have hi : ∀ᶠ θ in 𝓝[>] 0, 0 ≤ (f θ).im := by
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
    simp only [f,base_im,add_im,ofReal_im,mul_im,I_re,I_im,mul_zero,mul_one,
      zero_add,add_zero,add_re,ofReal_re,mul_re,sub_zero]
    exact mul_nonneg zero_le_two (mul_nonneg (Real.sin_pos_of_mem_Ioo hθ).le
      (Real.sinh_pos_iff.mpr hu).le)
  have hg : Continuous (fun θ : ℝ => exp (m * (((θ:ℂ) + u*I)*I))) := by fun_prop
  have hp := upper_power ha ht hi (↑(-x):ℂ)
  rw [← he] at hp
  exact ((hg.tendsto 0).mono_left nhdsWithin_le_nhds).mul hp

theorem vertical_phase (x r : ℝ) (m : ℕ) (θ u : ℝ) (h : base r (θ + u*I) ≠ 0) :
    (cylinderMode x r m (θ + u*I)).im =
      ‖cylinderMode x r m (θ + u*I)‖ *
        Real.sin (m*θ + (base r (θ + u*I)).arg * (-x)) := by
  rw [cylinderMode,cpow_def_of_ne_zero h,← Complex.exp_add,exp_im,norm_exp]
  simp [log_im,mul_im]

theorem vertical_pi (x r : ℝ) (m : ℕ) (u : ℝ) :
    (cylinderMode x r m (↑π + u*I)).im = 0 := by
  have hb : 0 < (base r (↑π + u*I)).re := by
    rw [base_re]
    simpa using mul_pos zero_lt_two (add_pos (Real.cosh_pos r) (Real.cosh_pos u))
  have ha : (base r (↑π + u*I)).arg = 0 := arg_eq_zero_iff.mpr ⟨hb.le,by simp [base_im]⟩
  rw [vertical_phase x r m π u (slitPlane_ne_zero (Or.inl hb)),ha,zero_mul,add_zero,
    Real.sin_nat_mul_pi,mul_zero]

def jump (x r : ℝ) (m : ℕ) (u : ℝ) :=
  if r < u then -Real.sin (π*x) * (decay m u * (2*(Real.cosh u - Real.cosh r)) ^ (-x)) else 0

theorem vertical_jump (x : ℝ) (m : ℕ) (hr : 0 < r) (hu : 0 < u) (hne : u ≠ r) :
    (cylinderMode x r m (↑(0:ℝ) + u*I)).im = jump x r m u := by
  have he : base r (↑(0:ℝ) + u*I) = ↑(2 * (Real.cosh r - Real.cosh u)) := by
    simp [base,cos_mul_I]
  have hn : 2 * (Real.cosh r - Real.cosh u) ≠ 0 := mul_ne_zero two_ne_zero
    (sub_ne_zero.mpr (fun h =>
      hne (Real.cosh_strictMonoOn.injOn (mem_Ici.mpr hu.le) (mem_Ici.mpr hr.le) h.symm)))
  rw [vertical_phase x r m 0 u (by rw [he];exact ofReal_ne_zero.mpr hn),
    cylinderMode_norm,he,mul_zero,zero_add,jump]
  rcases lt_or_gt_of_ne hne with h|h
  · have hp := Real.cosh_strictMonoOn (mem_Ici.mpr hu.le) (mem_Ici.mpr hr.le) h
    simp only [ite_eq_right h.not_gt,
      arg_ofReal_of_nonneg (mul_pos zero_lt_two (sub_pos.mpr hp)).le,
      zero_mul,Real.sin_zero,mul_zero]
  · have hp := Real.cosh_strictMonoOn (mem_Ici.mpr hr.le) (mem_Ici.mpr hu.le) h
    have hs := mul_neg_of_pos_of_neg zero_lt_two (sub_neg.mpr hp)
    rw [ite_eq_left h,arg_ofReal_of_neg hs,norm_real,Real.norm_eq_abs,abs_of_neg hs,
      show -(2 * (Real.cosh r - Real.cosh u)) = 2*(Real.cosh u - Real.cosh r) by ring,
      mul_neg,Real.sin_neg,show (↑(0:ℝ) + (u:ℂ)*I).im = u by simp]
    ring

end Quench.Thermal
end
