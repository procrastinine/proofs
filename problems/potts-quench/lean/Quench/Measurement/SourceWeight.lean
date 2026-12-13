module

public import Quench.Measurement.SourceClock

/-!
# Variation of the averaging weight in the source inverse
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Real
namespace Quench.Thermal.Source

variable {x r a b t y u v : ℝ}

/-- Vanishing at both endpoints removes the need to differentiate data. -/
def weight (x v u : ℝ) := (v-u)^x * speed u

def slope (x v u : ℝ) := 1/(2*u) + 1/(2*(u+4)) - x/(v-u)

def weightDeriv (x v u : ℝ) := weight x v u * slope x v u

theorem weight_continuous (hx : 0 < x) (v : ℝ) : Continuous (weight x v) :=
  (Continuous.rpow_const (by fun_prop : Continuous (fun u => v-u)) fun _ => .inr hx.le).mul
    speed_continuous

theorem weight_zero (x v : ℝ) : weight x v 0 = 0 := by simp [weight,speed]

theorem weight_end (hx : 0 < x) (v : ℝ) : weight x v v = 0 := by
  simp [weight,zero_rpow hx.ne']

theorem weight_pos (x : ℝ) (hu : u ∈ Ioo (0:ℝ) v) : 0 < weight x v u :=
  mul_pos (rpow_pos_of_pos (sub_pos.mpr hu.2) x) (speed_pos hu.1)

theorem speed_deriv (hu : 0 < u) :
    HasDerivAt speed (speed u * (1/(2*u)+1/(2*(u+4)))) u := by
  have hd := ((hasDerivAt_id' u).mul ((hasDerivAt_id' u).add_const 4)).sqrt
    (by positivity : u*(u+4) ≠ 0)
  have hp := sqrt_pos.mpr (by positivity : 0 < u*(u+4))
  convert hd using 1
  · rfl
  simp only [Pi.mul_apply]
  unfold speed
  field_simp
  rw [sq_sqrt (by positivity)]

theorem weight_deriv (x : ℝ) (hu : u ∈ Ioo (0:ℝ) v) :
    HasDerivAt (weight x v) (weightDeriv x v u) u := by
  have hp := sub_pos.mpr hu.2
  have hd := (((hasDerivAt_id' u).const_sub v).rpow_const (p := x) (.inl hp.ne')).mul
    (speed_deriv hu.1)
  convert hd using 1
  · rfl
  rw [weightDeriv,weight,slope,rpow_sub_one hp.ne']
  ring

theorem slope_anti (hx : 0 < x) : AntitoneOn (slope x v) (Ioo 0 v) := by
  intro a ha b hb h
  have h₁ := ha.1
  have h₂ := hb.2
  unfold slope
  gcongr

theorem weight_peak (hx : 0 < x) (hv : 0 < v) :
    ∃ y ∈ Ioo (0:ℝ) v, IsMaxOn (weight x v) (Icc 0 v) y ∧
      (∀ u ∈ Ioo 0 y, 0 ≤ weightDeriv x v u) ∧
      (∀ u ∈ Ioo y v, weightDeriv x v u ≤ 0) := by
  obtain ⟨y,hy,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hv.le)
    (weight_continuous hx v).continuousOn
  have hp : 0 < weight x v y := (weight_pos x (show v/2 ∈ Ioo (0:ℝ) v from
    ⟨half_pos hv,half_lt_self hv⟩)).trans_le (hm ⟨(half_pos hv).le,(half_lt_self hv).le⟩)
  have h₁ : 0 < y := hy.1.lt_of_ne fun h => hp.ne (by rw [← h,weight_zero])
  have h₂ : y < v := hy.2.lt_of_ne fun h => hp.ne (by rw [h,weight_end hx])
  have h₃ : y ∈ Ioo (0:ℝ) v := ⟨h₁,h₂⟩
  have hh := (hm.isLocalMax (Icc_mem_nhds h₁ h₂)).hasDerivAt_eq_zero (weight_deriv x h₃)
  have h₄ : slope x v y = 0 := (mul_eq_zero.mp hh).resolve_left hp.ne'
  refine ⟨y,h₃,hm,?_,?_⟩
  · intro u hu
    have hu' : u ∈ Ioo (0:ℝ) v := ⟨hu.1,hu.2.trans h₂⟩
    exact mul_nonneg (weight_pos x hu').le (h₄ ▸ slope_anti hx hu' h₃ hu.2.le)
  · intro u hu
    have hu' : u ∈ Ioo (0:ℝ) v := ⟨h₁.trans hu.1,hu.2⟩
    exact mul_nonpos_of_nonneg_of_nonpos (weight_pos x hu').le
      (h₄ ▸ slope_anti hx h₃ hu' hu.1.le)

private theorem variation_rise {f g : ℝ → ℝ} (h : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (g t) t) (hp : ∀ t ∈ Ioo a b, 0 ≤ g t) :
    IntervalIntegrable g volume a b ∧ (∫ t in a..b, |g t|) = f b - f a := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le h).mpr
    (intervalIntegral.integrableOn_deriv_of_nonneg hc hd hp)
  refine ⟨hi,?_⟩
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h hc hd hi,
    intervalIntegral.integral_of_le h,intervalIntegral.integral_of_le h,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht => abs_of_nonneg (hp t ht)

theorem weight_variation (hx : 0 < x) (hv : 0 < v) :
    IntervalIntegrable (weightDeriv x v) volume 0 v ∧
      ∃ y ∈ Ioo (0:ℝ) v, IsMaxOn (weight x v) (Icc 0 v) y ∧
        (∫ t in (0:ℝ)..v, |weightDeriv x v t|) = 2 * weight x v y := by
  obtain ⟨y,hy,hm,h₁,h₂⟩ := weight_peak hx hv
  have hc := weight_continuous hx v
  have hd := fun t (ht : t ∈ Ioo 0 y) =>
    weight_deriv x (show t ∈ Ioo 0 v from ⟨ht.1,ht.2.trans hy.2⟩)
  obtain ⟨hi,h₃⟩ := variation_rise hy.1.le hc.continuousOn hd h₁
  obtain ⟨hj,h₄⟩ := variation_rise hy.2.le (f := fun t => -weight x v t)
    (g := fun t => -weightDeriv x v t) hc.neg.continuousOn
    (fun t ht => (weight_deriv x (show t ∈ Ioo 0 v from ⟨hy.1.trans ht.1,ht.2⟩)).neg)
    (fun t ht => neg_nonneg.mpr (h₂ t ht))
  have hj' : IntervalIntegrable (weightDeriv x v) volume y v := by
    change IntervalIntegrable (-weightDeriv x v) volume y v at hj
    simpa using hj.neg
  refine ⟨hi.trans hj',y,hy,hm,?_⟩
  simp only [abs_neg] at h₄
  rw [← intervalIntegral.integral_add_adjacent_intervals hi.abs hj'.abs,h₃,h₄,
    weight_zero,weight_end hx]
  ring

theorem weight_integrable (hx : 0 < x) (hv : 0 < v) :
    IntervalIntegrable (weightDeriv x v) volume 0 v := (weight_variation hx hv).1

end Quench.Thermal.Source
end
