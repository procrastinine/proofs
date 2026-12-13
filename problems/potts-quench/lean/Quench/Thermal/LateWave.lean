module

public import Quench.Thermal.EdgeSection
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# An antiderivative valid at every momentum

Keep the integral of the cosine over the thermal cone as a sinc term.
The two remaining coefficients are regular at zero momentum, and the
same antiderivative covers zero and nonzero modes.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Real
namespace Quench.Thermal

variable {x u v r t T κ b y : ℝ}


def lateCos (x κ : ℝ) :=
  (1+x*edgeCos x κ+κ*edgeSin x κ)/(x^2+κ^2)

def lateSin (x κ : ℝ) :=
  (-κ/x+x*edgeSin x κ-κ*edgeCos x κ)/(x^2+κ^2)

def lateWave (x κ u : ℝ) :=
  front κ u / x + lateCos x κ * cos (κ*u) + lateSin x κ * sin (κ*u)

def lateSlice (x κ u : ℝ) :=
  exp (-x*u) * (front κ u + edgeSignal x κ u)

theorem front_eq (hk : κ ≠ 0) (u : ℝ) : front κ u = sin (κ*u) / κ := by
  by_cases hu : u = 0
  · simp [hu,front]
  rw [front,sinc_of_ne_zero (mul_ne_zero hk hu)]
  field_simp

theorem front_deriv (κ u : ℝ) : HasDerivAt (front κ) (cos (κ*u)) u := by
  by_cases hk : κ = 0
  · rw [hk,show front 0 = fun u => u by ext; simp [front],zero_mul,cos_zero]
    exact hasDerivAt_id' _
  rw [funext (front_eq hk)]
  convert (((hasDerivAt_id' u).const_mul κ).sin.div_const κ) using 1
  field_simp

theorem front_bound (κ : ℝ) (hu : 0 ≤ u) : |front κ u| ≤ u := by
  rw [front,abs_mul,abs_of_nonneg hu]
  exact mul_le_of_le_one_right hu (abs_sinc_le_one _)

theorem late_coefficients (hx : 0 < x) (κ : ℝ) :
    x*lateCos x κ - κ*lateSin x κ = 1/x + edgeCos x κ ∧
      x*lateSin x κ + κ*lateCos x κ = edgeSin x κ := by
  unfold lateCos lateSin
  constructor <;> field_simp <;> ring

theorem late_primitive (hx : 0 < x) (κ u : ℝ) :
    HasDerivAt (fun v => -(exp (-x*v) * lateWave x κ v)) (lateSlice x κ u) u := by
  have hp := (hasDerivAt_id' u).const_mul κ
  have hh := ((front_deriv κ u).div_const x).fun_add (hp.cos.const_mul (lateCos x κ))
    |>.fun_add (hp.sin.const_mul (lateSin x κ))
  have he := (hasDerivAt_id' u).const_mul (-x)
  obtain ⟨h₁,h₂⟩ := late_coefficients hx κ
  convert (he.exp.fun_mul hh).neg using 1
  · rfl
  rw [lateSlice,edgeSignal,← h₂,
    show edgeCos x κ = x*lateCos x κ - κ*lateSin x κ - 1/x by linarith]
  field_simp
  ring

theorem late_wave_bound (hx : 0 < x) (κ : ℝ) (hu : 0 ≤ u) :
    |lateWave x κ u| ≤ u/x + |lateCos x κ| + |lateSin x κ| := by
  unfold lateWave
  have h (a b : ℝ) (hb : |b| ≤ 1) : |a*b| ≤ |a| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg a) hb
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ?_ (h _ _ (abs_cos_le_one _)))) (h _ _ (abs_sin_le_one _)))
  rw [abs_div,abs_of_pos hx]
  exact div_le_div_of_nonneg_right (front_bound κ hu) hx.le

theorem late_vanish (hx : 0 < x) (κ : ℝ) :
    Tendsto (fun v => -(exp (-x*v) * lateWave x κ v)) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun v : ℝ => v * exp (-x*v)) atTop (𝓝 0) := by
    simpa only [rpow_one] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 x hx
  have h₂ : Tendsto (fun v : ℝ => exp (-x*v)) atTop (𝓝 0) := by
    simpa only [rpow_zero,one_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 x hx
  have h₃ := ((h₁.div_const x).add (h₂.const_mul |lateCos x κ|)).add (h₂.const_mul |lateSin x κ|)
  simp only [zero_div,mul_zero,add_zero] at h₃
  refine squeeze_zero_norm' ?_ h₃
  filter_upwards [eventually_ge_atTop 0] with v hv
  rw [norm_neg,norm_mul,norm_of_nonneg (exp_pos _).le,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (late_wave_bound hx κ hv) (exp_pos _).le).trans_eq (by ring)

theorem lateSlice_integrable (hx : 0 < x) (κ : ℝ) :
    IntegrableOn (lateSlice x κ) (Ioi 0) := by
  have hi : IntegrableOn (fun u => u * exp (-x*u)) (Ioi 0) := by
    simpa only [rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := 1) (by norm_num) (p := 1) one_pos hx
  have hc := (decay_integrable hx 0).const_mul (|edgeCos x κ|+|edgeSin x κ|)
  have hm : Measurable (lateSlice x κ) := by unfold lateSlice front edgeSignal; fun_prop
  refine (hi.add hc).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have he : |edgeSignal x κ u| ≤ |edgeCos x κ|+|edgeSin x κ| := by
    unfold edgeSignal
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))
      (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _))
  rw [lateSlice,norm_mul,norm_of_nonneg (exp_pos _).le,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add (front_bound κ (mem_Ioi.mp hu).le) he)) (exp_pos _).le).trans_eq ?_
  simp only [Pi.add_apply,decay]
  ring

theorem lateSlice_integral (hx : 0 < x) (κ : ℝ) (ht : 0 ≤ t) :
    (∫ u in Ioi t, lateSlice x κ u) = exp (-x*t) * lateWave x κ t := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ => late_primitive hx κ u)
    ((lateSlice_integrable hx κ).mono_set (Ioi_subset_Ioi ht)) (late_vanish hx κ),
    zero_sub,neg_neg]

end Quench.Thermal
end
