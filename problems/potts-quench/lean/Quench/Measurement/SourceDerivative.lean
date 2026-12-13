module

public import Quench.Measurement.SourceClock

/-!
# The leading singularity of a single arrival
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Real
namespace Quench.Thermal.Source

variable {x r a b t y u v : ℝ}

theorem density_eq (x r : ℝ) (ht : |r| < t) :
    pointDens x r (t-|r|) = (height t-height r)^(-x) := by
  have h := shape_product x (q := (|r|,t)) (by simpa using ht)
  simp only [cosh_abs] at h
  rw [pointDens,show t-|r|+2*|r| = t+|r| by ring,h,height,height]
  congr 1
  ring

theorem density_deriv (hx : 0 < x) (hx' : 2*x < 1) (r : ℝ) (ht : 0 < t) :
    HasDerivAt (fun b => ∫ s in (0:ℝ)..b, pointDens x r s) (pointDens x r t) t := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mpr
    ((pointDens_integrable hx hx' r).mono_set fun s hs => hs.1)
  have hs : StronglyMeasurable (pointDens x r) := by unfold pointDens shape;fun_prop
  refine intervalIntegral.integral_hasDerivAt_right hi hs.stronglyMeasurableAtFilter ?_
  unfold pointDens shape
  exact ContinuousAt.mul (ContinuousAt.rpow_const (by fun_prop)
    (.inl (mul_pos zero_lt_two (sinh_pos_iff.mpr (by positivity))).ne'))
    (ContinuousAt.rpow_const (by fun_prop)
      (.inl (mul_pos zero_lt_two (sinh_pos_iff.mpr (by positivity))).ne'))

/-- After the first arrival a point loss has the Abel derivative.
There is no assertion about a derivative at the arrival itself. -/
theorem loss_deriv (hx : 0 < x) (hx' : 2*x < 1) (hu : height r < u) :
    HasDerivAt (loss x r)
      (2 / mass x ^ 2 * (u-height r)^(-x) * (speed u)⁻¹) u := by
  have hp := (height_nonneg _).trans_lt hu
  have ht := (age_lt hp.le).mpr hu
  have hh := ((density_deriv hx hx' r (sub_pos.mpr ht)).comp u
    ((age_deriv hp).sub_const |r|)).const_mul (2/mass x^2)
  rw [density_eq _ _ ht,height_age hp.le,← mul_assoc] at hh
  refine hh.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hu] with v hv
  have he := (age_lt ((height_nonneg _).trans hv.le)).mpr hv
  have h := point_loss hx hx' r (sub_pos.mpr he).le
  rwa [add_sub_cancel] at h

end Quench.Thermal.Source
end
