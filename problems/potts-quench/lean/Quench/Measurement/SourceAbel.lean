module

public import Quench.Measurement.SourceDerivative
public import Quench.Measurement.SourceBeta
public import Quench.Measurement.SourceWeight
public import Quench.Thermal.Cylinder

/-!
# Reconstructing the ramp from a single point trace
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Real
namespace Quench.Thermal.Source

variable {x r a b t y u v : ℝ}

/-- Integration against the derivative of the weight is stable on
continuous data. Its input uses the squared chord time coordinate. -/
def recover (x : ℝ) (D : ℝ → ℝ) (v : ℝ) :=
  -(intensity x/(2*π*x)) * ∫ u in (0:ℝ)..v, weightDeriv x v u * D u

def ramp (v y : ℝ) := max (v-y) 0

theorem loss_continuous_right (hx : 0 < x) (hx' : 2*x < 1) (r : ℝ) :
    Continuous (loss x r) :=
  (loss_continuous hx hx').comp (continuous_const.prodMk continuous_id')

theorem product_deriv (hx : 0 < x) (hx' : 2*x < 1) (hu : u ∈ Ioo (height r) v) :
    HasDerivAt (fun t => weight x v t * loss x r t)
      (weightDeriv x v u * loss x r u + 2 / mass x ^ 2 * pair x (height r) v u) u := by
  have hp := (height_nonneg _).trans_lt hu.1
  have hd := (weight_deriv x (show u ∈ Ioo (0:ℝ) v from ⟨hp,hu.2⟩)).mul
    (loss_deriv hx hx' hu.1)
  have hs := speed_pos hp
  convert hd using 1
  rw [weight,pair]
  field_simp

theorem loss_integrable (hx : 0 < x) (hx' : 2*x < 1) (hv : 0 < v)
    (ha : 0 ≤ a) (hb : a ≤ b) (hb' : b ≤ v) (r : ℝ) :
    IntervalIntegrable (fun t => weightDeriv x v t * loss x r t) volume a b := by
  have hi := (weight_integrable hx hv).mul_continuousOn
    (loss_continuous_right hx hx' r).continuousOn
  exact hi.mono_set (by rw [uIcc_of_le hb,uIcc_of_le hv.le]; exact Icc_subset_Icc ha hb')

theorem before_arrival (x : ℝ) (ha : 0 ≤ a) (hb : a ≤ height r) (v : ℝ) :
    (∫ t in (0:ℝ)..a, weightDeriv x v t * loss x r t) = 0 := by
  suffices (∫ t in (0:ℝ)..a, weightDeriv x v t * loss x r t) =
      ∫ _t in (0:ℝ)..a, (0:ℝ) by simpa using this
  refine intervalIntegral.integral_congr ?_
  rw [uIcc_of_le ha]
  exact fun t ht => by dsimp;rw [loss_zero x (ht.2.trans hb),mul_zero]

theorem point_integral (hx : 0 < x) (hx' : 2*x < 1) (hv : 0 < v) (r : ℝ) :
    (∫ t in (0:ℝ)..v, weightDeriv x v t * loss x r t) =
      -(2/mass x^2) * (ramp v (height r) * (π*x/sin (π*x))) := by
  rcases le_or_gt v (height r) with h|h
  · rw [before_arrival x hv.le h,ramp,max_eq_right (sub_nonpos.mpr h),zero_mul,mul_zero]
  have h₀ := height_nonneg r
  have hi := loss_integrable hx hx' hv h₀ h.le le_rfl r
  have hj := (pair_integrable hx (by linarith) h).const_mul (2 / mass x ^ 2)
  have hc := (weight_continuous hx v).mul (loss_continuous_right hx hx' r)
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h.le hc.continuousOn
    (fun _ hu => product_deriv hx hx' hu) (hi.add hj)
  simp only [Pi.mul_apply] at hh
  rw [intervalIntegral.integral_add hi hj,intervalIntegral.integral_const_mul,
    pair_value hx (by linarith) h,weight_end hx,loss_zero x le_rfl,zero_mul,mul_zero,
    sub_zero] at hh
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (loss_integrable hx hx' hv le_rfl h₀ h.le r) hi,before_arrival x h₀ le_rfl,
    zero_add,ramp,max_eq_left (sub_nonneg.mpr h.le),neg_mul]
  exact eq_neg_of_add_eq_zero_left hh

/-- A source on the endpoint contributes exactly zero. Its mass
can still be read from the right derivative with respect to `v`. -/
theorem recover_point (hx : 0 < x) (hx' : 2*x < 1) (hv : 0 < v) (r : ℝ) :
    recover x (loss x r) v = ramp v (height r) := by
  have hm := mass_pos hx (by linarith)
  have hs := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hx)
    (by nlinarith [pi_pos] : π*x < π)
  rw [recover,point_integral hx hx' hv,intensity]
  field_simp

theorem recover_stable (hx : 0 < x) (hx' : x < 1) (hv : 0 < v) :
    ∃ y ∈ Ioo (0:ℝ) v, IsMaxOn (weight x v) (Icc 0 v) y ∧
      ∀ D E : ℝ → ℝ, ContinuousOn D (Icc 0 v) → ContinuousOn E (Icc 0 v) →
      ∀ ε : ℝ, (∀ t ∈ Icc 0 v, |D t - E t| ≤ ε) →
      |recover x D v - recover x E v| ≤ intensity x * ε * weight x v y / (π*x) := by
  obtain ⟨hi,y,hy,hm,he⟩ := weight_variation hx hv
  refine ⟨y,hy,hm,?_⟩
  intro D E hd hE ε hε
  have hp := intensity_pos hx hx'
  have h₁ := hi.mul_continuousOn (g := D) (by rwa [uIcc_of_le hv.le])
  have h₂ := hi.mul_continuousOn (g := E) (by rwa [uIcc_of_le hv.le])
  have h₃ := intervalIntegral.integral_mono_on hv.le (h₁.sub h₂).abs
    (hi.abs.const_mul ε) (fun t ht => by
      rw [← mul_sub,abs_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right (hε t ht) (abs_nonneg _))
  rw [intervalIntegral.integral_const_mul,he] at h₃
  rw [recover,recover,← mul_sub,abs_mul,abs_neg,abs_of_pos (by positivity),
    ← intervalIntegral.integral_sub h₁ h₂]
  exact (mul_le_mul_of_nonneg_left
    ((intervalIntegral.abs_integral_le_integral_abs hv.le).trans h₃) (by positivity)).trans_eq
    (by ring)

end Quench.Thermal.Source
end
