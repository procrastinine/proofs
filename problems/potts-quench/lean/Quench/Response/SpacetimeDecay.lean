module

public import Quench.Response.ThresholdConverse
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Fourier decay of spacetime measurements

We integrate by parts twice in each variable, retaining a product
bound in the two frequencies. In particular the weight needed for a
sharp time endpoint also suffices for any smooth spacetime test.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Complex
open scoped ContDiff

namespace Quench

theorem packet_derivative {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (u : ℝ) : packet (deriv f) u = -(u:ℂ) * I * packet f u := by
  let v := fun t => (f t:ℂ)
  let v' := fun t => ((deriv f t:ℝ):ℂ)
  let w' := fun t => (u:ℂ)*I*wave u t
  have hv : ∀ x ∈ tsupport (wave u), HasDerivAt v (v' x) x :=
    fun x _ => ((contDiff_infty_iff_deriv.mp hf).1 x).hasDerivAt.ofReal_comp
  have hvk : HasCompactSupport v := hk.comp_left (g := Complex.ofReal) ofReal_zero
  have hvk' : HasCompactSupport v' := hk.deriv.comp_left (g := Complex.ofReal) ofReal_zero
  have hd := (contDiff_infty_iff_deriv.mp hf).2.continuous
  have hi : Integrable (wave u * v') volume :=
    ((wave_continuous u).mul (continuous_ofReal.comp hd)).integrable_of_hasCompactSupport
      hvk'.mul_left
  have hj : Integrable (w' * v) volume :=
    ((continuous_const.mul (wave_continuous u)).mul
      (continuous_ofReal.comp hf.continuous)).integrable_of_hasCompactSupport hvk.mul_left
  have hc : HasCompactSupport (wave u * v) := hvk.mul_left
  have he := integral_mul_deriv_eq_deriv_mul (fun x _ => wave_deriv u x) hv hi hj
    (hc.is_zero_at_infty.mono_left atBot_le_cocompact)
    (hc.is_zero_at_infty.mono_left atTop_le_cocompact)
  simpa only [mul_assoc,integral_const_mul,sub_zero,zero_sub,neg_mul,packet,v',v,w'] using he

def timeDifferential (F : (ℝ × ℝ) → ℝ) (z : ℝ × ℝ) := fderiv ℝ F z (0,1)

variable {F : (ℝ × ℝ) → ℝ}

theorem timeDifferential_smooth (hs : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (timeDifferential F) :=
  (hs.fderiv_right (by simp)).clm_apply contDiff_const

theorem timeDifferential_compact (hk : HasCompactSupport F) :
    HasCompactSupport (timeDifferential F) :=
  (hk.fderiv ℝ).comp_left (g := fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0,1)) rfl

theorem timeDifferential_eq (hs : ContDiff ℝ ∞ F) (X T : ℝ) :
    timeDifferential F (X,T) = deriv (fun t => F (X,t)) T := by
  have hi : HasDerivAt (fun t => (X,t)) (0,1) T :=
    (hasDerivAt_const T X).prodMk (hasDerivAt_id' T)
  exact (((hs.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt T hi).deriv.symm

theorem timeSlice_differential (hs : ContDiff ℝ ∞ F) (hk : HasCompactSupport F)
    (E X : ℝ) :
    timeSlice (timeDifferential F) E X = E * I * timeSlice F E X := by
  have hi : ContDiff ℝ ∞ (fun t => F (X,t)) := hs.comp (contDiff_const.prodMk contDiff_id)
  simpa only [timeSlice,timeDifferential_eq hs,packet,ofReal_neg,neg_neg] using
    packet_derivative hi (time_support hk X) (-E)

theorem spacetimePacket_differential (hs : ContDiff ℝ ∞ F) (hk : HasCompactSupport F)
    (q : Lab) :
    spacetimePacket (timeDifferential F) q = q.2 * I * spacetimePacket F q := by
  simp only [spacetimePacket,packetC,timeSlice_differential hs hk,mul_left_comm (wave _ _)
    ((q.2:ℂ) * I),integral_const_mul]

theorem spacetimePacket_integrable (hc : Continuous F) (hk : HasCompactSupport F)
    (q : Lab) : Integrable (fun z => labWave q z.1 z.2 * (F z:ℂ)) volume :=
  ((show Continuous (fun z : ℝ × ℝ => labWave q z.1 z.2) by unfold labWave wave; fun_prop).mul
    (continuous_ofReal.comp hc)).integrable_of_hasCompactSupport
    (hk.comp_left (g := Complex.ofReal) ofReal_zero).mul_left

theorem spacetimePacket_eq (hc : Continuous F) (hk : HasCompactSupport F) (q : Lab) :
    spacetimePacket F q = ∫ z, labWave q z.1 z.2 * (F z:ℂ) := by
  rw [Measure.volume_eq_prod, integral_prod _ (spacetimePacket_integrable hc hk q)]
  simp only [spacetimePacket, packetC, timeSlice, labWave, mul_assoc, integral_const_mul]

theorem spacetimePacket_swap (hc : Continuous F) (hk : HasCompactSupport F) (q : Lab) :
    spacetimePacket F q = spacetimePacket (F ∘ Prod.swap) (-q.2,-q.1) := by
  rw [spacetimePacket_eq hc hk,Measure.volume_eq_prod,
    integral_prod_symm _ (spacetimePacket_integrable hc hk q)]
  simp only [spacetimePacket,packetC,timeSlice,Function.comp_apply,Prod.swap_prod_mk,
    labWave,neg_neg,mul_comm (wave q.1 _) (wave (-q.2) _),mul_assoc,integral_const_mul]

theorem spacetimePacket_continuous (hc : Continuous F) (hk : HasCompactSupport F) :
    Continuous (spacetimePacket F) := by
  rw [show spacetimePacket F = fun q => ∫ z, labWave q z.1 z.2 * (F z:ℂ) from
    funext (spacetimePacket_eq hc hk)]
  refine continuous_of_dominated (bound := fun z => ‖F z‖)
    (fun q => (spacetimePacket_integrable hc hk q).aestronglyMeasurable)
    (fun q => ae_of_all _ fun z => ?_) (hc.integrable_of_hasCompactSupport hk).norm
    (ae_of_all _ fun z => ?_)
  · simp only [norm_mul,norm_labWave,one_mul,norm_real,le_refl]
  · unfold labWave wave
    fun_prop

theorem spacetimePacket_norm (hc : Continuous F) (hk : HasCompactSupport F) (q : Lab) :
    ‖spacetimePacket F q‖ ≤ ∫ z, ‖F z‖ := by
  rw [spacetimePacket_eq hc hk]
  exact (norm_integral_le_integral_norm _).trans_eq
    (by simp only [norm_mul,norm_labWave,one_mul,norm_real])

private theorem decay_step (hs : ContDiff ℝ ∞ F) (hk : HasCompactSupport F) {q : Lab}
    {C D : ℝ} (hC : ‖spacetimePacket F q‖ ≤ C)
    (hD : ‖spacetimePacket (timeDifferential (timeDifferential F)) q‖ ≤ D) :
    ‖spacetimePacket F q‖ ≤ 2 * (C+D) * softWeight q.2 := by
  rw [spacetimePacket_differential (timeDifferential_smooth hs) (timeDifferential_compact hk),
    spacetimePacket_differential hs hk] at hD
  simp only [norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs] at hD
  rw [softWeight,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have he : (1+|q.2|)^2 ≤ 2*(1+|q.2|^2) := by nlinarith [sq_nonneg (1-|q.2|)]
  linarith [mul_le_mul_of_nonneg_left he (norm_nonneg (spacetimePacket F q))]

theorem spacetimePacket_time (hs : ContDiff ℝ ∞ F) (hk : HasCompactSupport F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q, ‖spacetimePacket F q‖ ≤ C * timeWeight q := by
  have hs' := (timeDifferential_smooth (timeDifferential_smooth hs)).continuous
  have hk' := timeDifferential_compact (timeDifferential_compact hk)
  refine ⟨2 * ((∫ z, ‖F z‖) + ∫ z, ‖timeDifferential (timeDifferential F) z‖), by positivity,
    fun q => decay_step hs hk (spacetimePacket_norm hs.continuous hk q)
      (spacetimePacket_norm hs' hk' q)⟩

theorem spacetimePacket_space (hs : ContDiff ℝ ∞ F) (hk : HasCompactSupport F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q, ‖spacetimePacket F q‖ ≤ C * spaceWeight q := by
  obtain ⟨C,hC,hb⟩ := spacetimePacket_time (hs.comp (show ContDiff ℝ ∞
    (Prod.swap : ℝ × ℝ → ℝ × ℝ) from contDiff_snd.prodMk contDiff_fst)) (hk.comp_homeomorph (Homeomorph.prodComm _ _))
  refine ⟨C,hC,fun q => ?_⟩
  rw [spacetimePacket_swap hs.continuous hk]
  simpa only [timeWeight,spaceWeight,softWeight,abs_neg] using hb (-q.2,-q.1)

theorem spacetimePacket_product (hs : ContDiff ℝ ∞ F) (hk : HasCompactSupport F) :
    Controlled (fun q => spaceWeight q * timeWeight q) (spacetimePacket F) := by
  obtain ⟨C,_,hC⟩ := spacetimePacket_space hs hk
  obtain ⟨D,_,hD⟩ := spacetimePacket_space (timeDifferential_smooth (timeDifferential_smooth hs))
    (timeDifferential_compact (timeDifferential_compact hk))
  refine ⟨spacetimePacket_continuous hs.continuous hk,2*(C+D),fun q => ?_⟩
  exact (decay_step hs hk (hC q) (hD q)).trans_eq (by unfold timeWeight;ring)

end Quench
end
