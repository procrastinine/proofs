module

public import Kpz.Profile.WaveStepBranches

/-!
# Positive weights for the two monotone phases

Integrating by parts on each monotone branch leaves the sine integral
with a positive rational weight. The terms at infinity agree and cancel
in the difference between the two branches.
-/

@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory FourierTransform SchwartzMap
open scoped Topology ENNReal ContDiff

namespace Kpz.Profile.Step
namespace Sine

variable {z a r b t T : ℝ}

def weight (a t : ℝ) := 2 / (3*t+2*a)^2

def mass (a t : ℝ) := 2 / (3*(3*t+2*a))

def weighted (b a t : ℝ) := weight a t * sineIntegral (arg b a t)

def total (b a r : ℝ) := ∫ t in Ioi r, weighted b a t

def edge (b a t : ℝ) := (2/3 + a*mass a t)*sineIntegral (arg b a t)

lemma mass_deriv (ha : 0 < 3*t+2*a) : HasDerivAt (mass a) (-weight a t) t := by
  convert (hasDerivAt_const t (2:ℝ)).div
    ((((hasDerivAt_id' t).const_mul 3).add_const (2*a)).const_mul 3)
    (by dsimp; positivity) using 1
  · rfl
  unfold weight
  field_simp
  ring

lemma mass_tendsto (a : ℝ) : Tendsto (mass a) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_atTop_add_const_right _ (2*a)
    (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<3))).const_mul_atTop (by norm_num))

lemma weight_nonneg (a t : ℝ) : 0 ≤ weight a t := by unfold weight; positivity

lemma weight_integrable (ha : 0 < 3*r+2*a) : IntegrableOn (weight a) (Ioi r) := by
  apply integrableOn_Ioi_deriv_of_nonneg ((mass_deriv ha).neg.continuousAt.continuousWithinAt)
  · intro x hx
    simpa using (mass_deriv (a := a) (t := x) (by linarith [mem_Ioi.mp hx])).neg
  · exact fun x _ => weight_nonneg _ _
  exact (mass_tendsto a).neg

lemma weight_integral (ha : 0 < 3*r+2*a) : (∫ t in Ioi r, weight a t) = mass a r := by
  have h : ∀ x ∈ Ioi r, HasDerivAt (-mass a) (weight a x) x := by
    intro x hx
    simpa using (mass_deriv (a := a) (t := x) (by linarith [mem_Ioi.mp hx])).neg
  simpa using integral_Ioi_of_hasDerivAt_of_tendsto
    ((mass_deriv ha).neg.continuousAt.continuousWithinAt) h
    (weight_integrable ha) (mass_tendsto a).neg

lemma weighted_nonneg (hb : 0 ≤ b) (ht : 0 ≤ t+a) : 0 ≤ weighted b a t :=
  mul_nonneg (weight_nonneg _ _) (sineIntegral_nonneg (by unfold arg; positivity))

lemma weighted_upper (hb : 0 ≤ b) (ht : 0 ≤ t+a) : weighted b a t ≤ weight a t * (32/15) :=
  mul_le_mul_of_nonneg_left (sineIntegral_upper (by unfold arg; positivity)) (weight_nonneg _ _)

lemma weighted_measurable (b a : ℝ) : Measurable (weighted b a) := by
  unfold weighted weight
  refine Measurable.mul (by fun_prop) (sineIntegral_continuous.measurable.comp ?_)
  unfold arg
  fun_prop

lemma weighted_integrable (hb : 0 ≤ b) (ha : 0 < 3*r+2*a) (hr : 0 ≤ r+a) :
    IntegrableOn (weighted b a) (Ioi r) := by
  refine ((weight_integrable ha).mul_const (32/15:ℝ)).mono'
    (weighted_measurable b a).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx' : 0 ≤ x+a := by linarith [mem_Ioi.mp hx]
  rw [Real.norm_eq_abs,abs_of_nonneg (weighted_nonneg hb hx')]
  exact weighted_upper hb hx'

lemma total_upper (hb : 0 ≤ b) (ha : 0 < 3*r+2*a) (hr : 0 ≤ r+a) :
    total b a r ≤ mass a r * (32/15) := by
  rw [total,← weight_integral ha,← integral_mul_const]
  exact setIntegral_mono_on (weighted_integrable hb ha hr)
    ((weight_integrable ha).mul_const _) measurableSet_Ioi fun x hx =>
      weighted_upper hb (by linarith [mem_Ioi.mp hx])

lemma total_lower (hb : 0 ≤ b) (ha : 0 < 3*r+2*a) (hr : 0 ≤ r+a)
    (hT : r ≤ T) (ht : 0 ≤ T) (h : π ≤ arg b a T) : mass a T * (6/5) ≤ total b a r := by
  have hm : 0 < 3*T+2*a := by linarith
  have hi := weighted_integrable hb ha hr
  rw [total,← weight_integral hm,← integral_mul_const]
  refine le_trans (b := ∫ t in Ioi T, weighted b a t)
    (setIntegral_mono_on ((weight_integrable hm).mul_const _)
      (hi.mono_set (Ioi_subset_Ioi hT)) measurableSet_Ioi ?_)
    (setIntegral_mono_set hi ?_ (.of_forall fun _ hx => Ioi_subset_Ioi hT hx))
  · intro x hx
    have hx' := (mem_Ioi.mp hx).le
    refine mul_le_mul_of_nonneg_left (sineIntegral_lower (h.trans ?_)) (weight_nonneg a x)
    unfold arg
    gcongr
    linarith
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact weighted_nonneg hb (by linarith [mem_Ioi.mp hx])

lemma edge_deriv (b : ℝ) (ha : 0 < 3*t+2*a) :
    HasDerivAt (edge b a) (branch b a t - a*weighted b a t) t := by
  convert (((mass_deriv ha).const_mul a).const_add (2/3)).mul
    (primitive_deriv b a t) using 1
  · rfl
  have he : (2/3 + a*mass a t) * (3*t+2*a) = 2 * (t+a) := by
    unfold mass
    rw [add_mul,mul_assoc a,show 2 / (3*(3*t+2*a)) * (3*t+2*a) = 2/3 by
      rw [← div_div,div_mul_cancel₀ _ ha.ne']]
    ring
  unfold branch weighted
  linear_combination -b*t*sinc (arg b a t) * he

lemma edge_tendsto (hb : 0 < b) (a : ℝ) : Tendsto (edge b a) atTop (𝓝 (2/3 * (π/2))) := by
  have hu : Tendsto (arg b a) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ ((tendsto_pow_atTop
      (by norm_num : (2:ℕ) ≠ 0)).const_mul_atTop hb)
    filter_upwards [eventually_ge_atTop (1-a)] with t ht
    exact le_mul_of_one_le_right (by positivity : 0 ≤ b*t^2) (by linarith : 1 ≤ t+a)
  simpa only [mul_zero,add_zero,Function.comp_def] using!
    (((mass_tendsto a).const_mul a).const_add (2/3)).mul (sineIntegral_tendsto.comp hu)

lemma branch_integral (hb : 0 ≤ b) (ha : 0 < 3*r+2*a) (hr : 0 ≤ r+a)
    (hT : r ≤ T) : (∫ t in r..T, branch b a t) =
      edge b a T - edge b a r + a * ∫ t in r..T, weighted b a t := by
  have hw : IntervalIntegrable (weighted b a) volume r T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      ((weighted_integrable hb ha hr).mono_set Ioc_subset_Ioi_self)
  have hf : IntervalIntegrable (branch b a) volume r T := (branch_continuous b a).intervalIntegrable r T
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := fun t => branch b a t - a * weighted b a t)
    (fun t ht => edge_deriv b (a := a) (t := t) (by
      rw [uIcc_of_le hT] at ht
      linarith [ht.1])) (hf.sub (hw.const_mul a))
  rw [intervalIntegral.integral_sub hf (hw.const_mul a),
    intervalIntegral.integral_const_mul] at he
  linarith

lemma branch_tendsto (hb : 0 < b) (ha : 0 < 3*r+2*a) (hr : 0 ≤ r+a) :
    Tendsto (fun T => ∫ t in r..T, branch b a t) atTop
      (𝓝 (2/3 * (π/2) - edge b a r + a * total b a r)) := by
  have hw := intervalIntegral_tendsto_integral_Ioi r (weighted_integrable hb.le ha hr)
    (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop)
  refine (((edge_tendsto hb a).sub_const (edge b a r)).add (hw.const_mul a)).congr' ?_
  filter_upwards [eventually_ge_atTop r] with T hT
  exact (branch_integral hb.le ha hr hT).symm

theorem mixed_formula (hz : 0 < z) :
    2 * mixedLimit z = total (z^3) 1 0 + total (z^3) (-1) 1 + centre (z^3) := by
  have hb : 0 < z^3 := by positivity
  have hx := branch_tendsto hb (by norm_num : (0:ℝ) < 3*0+2*1) (by norm_num)
  have hy := branch_tendsto hb (by norm_num : (0:ℝ) < 3*1+2*(-1)) (by norm_num)
  have hz' : Tendsto (fun T => (z*T)^2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp (tendsto_id.const_mul_atTop hz)
  have h := ((mixed_tendsto z).comp hz').const_mul 2
  have he := tendsto_nhds_unique (h.congr'
    (f₂ := fun T => (∫ t in (0:ℝ)..T, branch (z^3) 1 t) -
      (∫ t in (1:ℝ)..T, branch (z^3) (-1) t) + centre (z^3))
    ((eventually_ge_atTop (1:ℝ)).mono fun _ hT => branches hz hT))
    ((hx.sub hy).add_const _)
  have e₁ : edge (z^3) 1 0 = 0 := by simp [edge,arg,sineIntegral]
  have e₂ : edge (z^3) (-1) 1 = 0 := by simp [edge,arg,sineIntegral]
  rw [he,e₁,e₂]
  ring

end Sine
end Kpz.Profile.Step
