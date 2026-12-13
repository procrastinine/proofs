module

public import Quench.Thermal.Moments

/-!
# Recovering momentum tails from the thermal cylinder

At the opposite angle the cylinder denominator is four times the
square of cosh(z/2). It stays uniformly away from zero in every closed
substrip, so the Gaussian smoothing theorem supplies all the required
exponential moments without assuming them in advance.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Complex
open scoped Real

namespace Quench.Thermal

def opposite (x : ℝ) (z : ℂ) := denominator π z ^ (↑(-x):ℂ) / intensity x

variable {ν : Measure Lab} {C : ℝ → ℝ → ℝ} {x a : ℝ} {z : ℂ}

theorem ExponentialMoments.finite {e : Lab → ℝ} (h : ExponentialMoments ν e) : IsFiniteMeasure ν := by
  have hp := Real.pi_pos
  have hi : Integrable (fun _ => (1:ℝ)) ν := by
    refine (h (π/2) ⟨half_pos hp,half_lt_self hp⟩).mono' (by fun_prop)
      (ae_of_all _ fun q => ?_)
    rw [norm_one,Real.one_le_exp_iff]
    positivity
  exact (integrable_const_iff.mp hi).resolve_left one_ne_zero

theorem denominator_opposite (z : ℂ) : denominator π z = 4 * cosh (z/2)^2 := by
  have ht := cosh_two_mul (z/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℂ) ≠ 0)] at ht
  rw [denominator,Complex.cos_pi,ht,cosh_sq]
  ring

theorem cosh_re_formula (z : ℂ) : (cosh z).re = Real.cosh z.re * Real.cos z.im := by
  conv_lhs => rw [← re_add_im z,cosh_add,cosh_mul_I,sinh_mul_I]
  simp [mul_re,← Complex.ofReal_cos]

theorem denominator_opposite_lower (ha : a ∈ Ioo 0 π) (hz : |z.im| ≤ a) :
    4 * Real.cos (a/2)^2 ≤ ‖denominator π z‖ := by
  have hp : 0 < Real.cos (a/2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [ha.1,Real.pi_pos],by linarith [ha.2]⟩
  have hc : Real.cos (a/2) ≤ Real.cos (z/2).im := by
    rw [← Real.cos_abs (z/2).im,div_ofNat_im,abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [ha.2,Real.pi_pos])
      (by linarith)
  have hl : Real.cos (a/2) ≤ ‖cosh (z/2)‖ := by
    refine hc.trans (le_trans ?_ (re_le_norm _))
    rw [cosh_re_formula]
    exact le_mul_of_one_le_left (hp.le.trans hc) (Real.one_le_cosh _)
  rw [denominator_opposite,norm_mul,norm_pow,show ‖(4:ℂ)‖ = 4 by norm_num]
  gcongr

theorem opposite_analytic (x : ℝ) (hz : |z.im| < π) : AnalyticAt ℂ (opposite x) z := by
  have hθ : π ∈ Ioo 0 (2*π) := ⟨Real.pi_pos,by linarith [Real.pi_pos]⟩
  exact (inverse_strip (-x) hθ (z := z) (by rwa [width_left le_rfl])).div_const

theorem opposite_bound (hx : 0 < x) (ha : a ∈ Ioo 0 π) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z, |z.im| ≤ a → ‖opposite x z‖ ≤ M := by
  have hp : 0 < Real.cos (a/2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [ha.1,Real.pi_pos],by linarith [ha.2]⟩
  refine ⟨(4*Real.cos (a/2)^2)^(-x) / ‖(intensity x:ℂ)‖,by positivity,fun z hz => ?_⟩
  rw [opposite,norm_div,norm_cpow_real]
  exact div_le_div_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos (by positivity) (denominator_opposite_lower ha hz)
      (neg_nonpos.mpr hx.le)) (norm_nonneg _)

theorem opposite_real (x r : ℝ) : opposite x r = ↑(normalized x r π) := by
  rw [opposite,denominator_real,normalized,cylinder,ofReal_div,ofReal_cpow
    (mul_nonneg zero_le_two (sub_nonneg.mpr ((Real.cos_le_one _).trans (Real.one_le_cosh _))))]

theorem MidpointPair.characteristic (h : MidpointPair ν C) (hx : 0 < x)
    (he : Agree C (normalized x)) : CharacteristicStrip ν Prod.fst (opposite x) π := by
  refine ⟨measurable_fst,by unfold opposite denominator;fun_prop,fun _ => opposite_analytic x,
    fun _ => opposite_bound hx,fun r hr => ?_⟩
  have hθ : π ∈ Ioo 0 (2*π) := ⟨Real.pi_pos,by linarith [Real.pi_pos]⟩
  rw [opposite_real,← he r hr ⟨hθ.1,hθ.2.le⟩,← h r hr π hθ]
  simp only [midpoint,midpointWave,sub_self,zero_mul,add_zero]

theorem MidpointPair.momentum (h : MidpointPair ν C) (hx : 0 < x)
    (ht : ExponentialMoments ν Prod.snd) (he : Agree C (normalized x)) :
    ExponentialMoments ν Prod.fst := by
  have _ := ht.finite
  exact fun _ ha => (h.characteristic hx he).moment ha

end Quench.Thermal
end
