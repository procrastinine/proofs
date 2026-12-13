module

public import Quench.Thermal.PhaseConverse

/-!
# Gaussian smoothing of a positive characteristic function

Translate a Gaussian average along a strip. For real translations,
the Fourier transform of the Gaussian identifies the result with a
positive spectrum damped by exp(−p²/(4b)). This damping makes the
spectral integral entire, so the identity extends through the strip.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Complex
open scoped Real

namespace Quench.Thermal

variable {Ω : Type*} [MeasurableSpace Ω]

def gaussian (b t : ℝ) := Real.exp (-b*t^2)

def regularized (b : ℝ) (z : ℂ) (y : ℝ) := exp (-(y:ℂ)^2/(4*b)) * exp ((y*I)*z)

def average (b : ℝ) (F : ℂ → ℂ) (z : ℂ) := ∫ t : ℝ, (gaussian b t:ℂ) * F (z+t)

structure CharacteristicStrip (μ : Measure Ω) (p : Ω → ℝ) (F : ℂ → ℂ) (d : ℝ) : Prop where
  frequency : Measurable p
  measurable : Measurable F
  analytic : ∀ z, |z.im| < d → AnalyticAt ℂ F z
  bound : ∀ a ∈ Ioo 0 d, ∃ M : ℝ, 0 ≤ M ∧ ∀ z, |z.im| ≤ a → ‖F z‖ ≤ M
  real : ∀ r : ℝ, r ≠ 0 → F r = ∫ ω, exp ((p ω * I) * ↑r) ∂μ

variable {b d : ℝ} {z : ℂ} {μ : Measure Ω} {p : Ω → ℝ} {F : ℂ → ℂ}

theorem gaussian_integrable (hb : 0 < b) : Integrable (gaussian b) := integrable_exp_neg_mul_sq hb

theorem gaussian_int (b : ℝ) : (∫ t, gaussian b t) = Real.sqrt (π/b) := integral_gaussian b

theorem gaussian_wave (hb : 0 < b) (r y : ℝ) :
    (∫ t : ℝ, (gaussian b t:ℂ) * exp ((y*I) * ↑(r+t))) =
      (↑(Real.sqrt (π/b)):ℂ) * regularized b r y := by
  have hp : 0 < (b:ℂ).re := hb
  have he := fourierIntegral_gaussian hp y
  rw [← integral_gaussian_complex hp] at he
  rw [← gaussian_int,← integral_complex_ofReal,regularized,← mul_assoc]
  simp only [gaussian,ofReal_exp,ofReal_mul,ofReal_neg,ofReal_pow]
  rw [← he,← integral_mul_const]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  dsimp only
  rw [ofReal_add,mul_add,Complex.exp_add,mul_comm I (y:ℂ)]
  ring

theorem regularized_norm (b : ℝ) (z : ℂ) (y : ℝ) :
    ‖regularized b z y‖ = Real.exp (-(y^2)/(4*b) - y*z.im) := by
  rw [regularized,norm_mul,norm_exp,norm_exp,← Real.exp_add,
    show -(y:ℂ)^2/(4*b) = (↑(-(y^2)/(4*b) : ℝ):ℂ) by push_cast;rfl,ofReal_re]
  simp [mul_re,mul_im,sub_eq_add_neg]

theorem regularized_bound (hb : 0 < b) (z : ℂ) (y : ℝ) :
    ‖regularized b z y‖ ≤ Real.exp (b*z.im^2) := by
  rw [regularized_norm,Real.exp_le_exp,sub_le_iff_le_add,div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (y+2*b*z.im)]

theorem CharacteristicStrip.average_analytic (h : CharacteristicStrip μ p F d)
    (hb : 0 < b) (hz : |z.im| < d) : AnalyticAt ℂ (average b F) z := by
  obtain ⟨a,ha,ha'⟩ := exists_between hz
  obtain ⟨M,_,hm⟩ := h.bound a ⟨(abs_nonneg _).trans_lt ha,ha'⟩
  refine analytic_integral (F := fun w t => (gaussian b t:ℂ) * F (w+t))
    (fun w => ?_) ((gaussian_integrable hb).mul_const M) ?_
  · exact ((show Continuous (fun t => (gaussian b t:ℂ)) by unfold gaussian;fun_prop).measurable.mul
      (h.measurable.comp (show Measurable (fun t : ℝ => w+t) by fun_prop))).aestronglyMeasurable
  filter_upwards [(continuous_im.abs.tendsto z).eventually (gt_mem_nhds ha)] with w hw
  intro t
  have ht : |(w+t).im| < a := by simpa using hw
  refine ⟨?_,?_⟩
  · exact differentiableAt_const _ |>.mul
      ((h.analytic _ (ht.trans ha')).differentiableAt.comp w (f := fun u : ℂ => u+t) (by fun_prop))
  · rw [norm_mul,norm_real,Real.norm_of_nonneg (show 0 ≤ gaussian b t from (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left (hm _ ht.le) (Real.exp_pos _).le

variable [IsFiniteMeasure μ]

theorem regularized_integrable (hp : Measurable p) (hb : 0 < b) (z : ℂ) :
    Integrable (fun ω => regularized b z (p ω)) μ := by
  refine (integrable_const (Real.exp (b*z.im^2))).mono' ?_
    (ae_of_all _ fun _ => regularized_bound hb z _)
  exact ((show Measurable (regularized b z) by unfold regularized;fun_prop).comp hp).aestronglyMeasurable

theorem regularized_analytic (μ : Measure Ω) [IsFiniteMeasure μ] (hp : Measurable p)
    (hb : 0 < b) (z : ℂ) :
    AnalyticAt ℂ (fun w => ∫ ω, regularized b w (p ω) ∂μ) z := by
  refine analytic_integral (F := fun w ω => regularized b w (p ω))
    (fun w => (regularized_integrable hp hb w).aestronglyMeasurable)
    (integrable_const (Real.exp (b*(z.im^2+1)))) ?_
  filter_upwards [((continuous_im.pow 2).tendsto z).eventually
    (gt_mem_nhds (show z.im^2 < z.im^2+1 by linarith))] with w hw
  intro ω
  exact ⟨by unfold regularized;fun_prop,(regularized_bound hb _ _).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hw.le hb.le))⟩

theorem CharacteristicStrip.average_real (h : CharacteristicStrip μ p F d) (hb : 0 < b)
    (r : ℝ) :
    average b F r = (↑(Real.sqrt (π/b)):ℂ) * ∫ ω, regularized b r (p ω) ∂μ := by
  let G (t : ℝ) (ω : Ω) := (gaussian b t:ℂ) * exp ((p ω * I) * ↑(r+t))
  have hi : Integrable (Function.uncurry G) (volume.prod μ) := by
    refine ((gaussian_integrable hb).mul_prod (integrable_const (1:ℝ))).mono' ?_
      (ae_of_all _ fun q => ?_)
    · have hp := h.frequency
      unfold Function.uncurry G gaussian
      apply Measurable.aestronglyMeasurable
      fun_prop
    · simp only [Function.uncurry,G,norm_mul,norm_real,Real.norm_of_nonneg
        (show 0 ≤ gaussian b q.1 from (Real.exp_pos _).le),norm_exp,mul_re,
        ofReal_re,ofReal_im,I_re,mul_zero,zero_mul,sub_zero,Real.exp_zero,mul_one]
      exact le_rfl
  have he := integral_integral_swap hi
  simp only [G,gaussian_wave hb,integral_const_mul] at he
  refine Eq.trans ?_ he
  apply integral_congr_ae
  have hn : ∀ᵐ t : ℝ, t ≠ -r := by rw [ae_iff];simp
  filter_upwards [hn] with t ht
  rw [← ofReal_add,h.real _ (fun h => ht (by linarith))]

theorem CharacteristicStrip.average_eq (h : CharacteristicStrip μ p F d)
    (hb : 0 < b) (hz : |z.im| < d) :
    average b F z = (↑(Real.sqrt (π/b)):ℂ) * ∫ ω, regularized b z (p ω) ∂μ := by
  let S := {w : ℂ | -d < w.im} ∩ {w : ℂ | w.im < d}
  have hs : Convex ℝ S := (convex_halfSpace_gt imLm.isLinear (-d)).inter
    (convex_halfSpace_lt imLm.isLinear d)
  have hd := (abs_nonneg _).trans_lt hz
  exact analytic_eq_of_real_ray (S := S) (F := average b F)
    (G := fun z => (↑(Real.sqrt (π/b)):ℂ) * ∫ ω, regularized b z (p ω) ∂μ)
    (fun w hw => h.average_analytic hb (abs_lt.mpr hw))
    (fun w _ => analyticAt_const.mul (regularized_analytic μ h.frequency hb w))
    hs.isPreconnected (by simp [S,hd]) (fun r hr => h.average_real hb r) (abs_lt.mp hz)

end Quench.Thermal
end
