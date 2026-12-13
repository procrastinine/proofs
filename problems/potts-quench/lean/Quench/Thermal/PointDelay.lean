module

public import Quench.Thermal.Point

/-!
# Arrival of the signal at a detector

The same positive product controls the initial plateau and the
strict decrease after the arrival time. It is useful to measure
the remaining age from the arrival, especially when the source
approaches the detector.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Real
namespace Quench.Thermal

variable {x u v r t T κ b y : ℝ}


def pointDens (x r s : ℝ) := shape x (s+2*|r|) * shape x s

theorem pointDens_pos (x r : ℝ) (hu : 0 < u) : 0 < pointDens x r u :=
  mul_pos (shape_pos x (by positivity)) (shape_pos x hu)

theorem pointDens_bound (hx : 0 < x) (r : ℝ) (hu : 0 < u) :
    pointDens x r u ≤ shape (2*x) u := by
  rw [pointDens,← shape_sq x hu]
  exact mul_le_mul_of_nonneg_right (shape_anti hx hu (by simp)) (shape_pos x hu).le

theorem pointDens_integrable (hx : 0 < x) (hx' : 2*x < 1) (r : ℝ) :
    IntegrableOn (pointDens x r) (Ioi 0) := by
  refine (shape_integrable (by positivity) hx').mono' (by unfold pointDens shape; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [norm_of_nonneg (pointDens_pos x r hs).le]
  exact pointDens_bound hx r hs

theorem point_delay (x r : ℝ) (ht : 0 ≤ t) :
    pointProfile x (r,|r|+t) = 2 / mass x ^ 2 * ∫ s in Ioi t, pointDens x r s := by
  have h : 0 ≤ |r|+t := by positivity
  rw [point_shift,translate_tail _ t]
  refine congrArg (2/mass x^2 * ·) (setIntegral_congr_fun measurableSet_Ioi ?_)
  intro s hs
  simp only [pointShift,pointDens,abs_of_nonneg h,max_eq_right (le_add_of_nonneg_right ht)]
  rcases le_total 0 r with hr|hr
  · rw [abs_of_nonneg hr]
    congr 2 <;> ring
  rw [abs_of_nonpos hr,mul_comm]
  congr 2 <;> ring

theorem point_difference (hx : 0 < x) (hx' : 2*x < 1) (r : ℝ) (ht : 0 ≤ t) (hT : t ≤ T) :
    pointProfile x (r,|r|+t) - pointProfile x (r,|r|+T) =
      2 / mass x ^ 2 * ∫ s in t..T, pointDens x r s := by
  rw [point_delay x r ht,point_delay x r (ht.trans hT),← mul_sub,
    intervalIntegral.integral_Ioi_sub_Ioi
      ((pointDens_integrable hx hx' r).mono_set (Ioi_subset_Ioi ht)) hT]

theorem point_strict (hx : 0 < x) (hx' : 2*x < 1) (r : ℝ) :
    StrictAntiOn (fun t => pointProfile x (r,t)) (Ici |r|) := by
  intro t ht T _ hT
  have h : 0 ≤ t-|r| := sub_nonneg.mpr ht
  have h' : t-|r| < T-|r| := by linarith
  have he := point_difference hx hx' r h h'.le
  rw [add_sub_cancel,add_sub_cancel] at he
  apply sub_pos.mp
  rw [he]
  refine mul_pos (div_pos zero_lt_two (sq_pos_of_pos (mass_pos hx (by linarith))))
    (intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun v hv =>
      pointDens_pos x r (h.trans_lt hv.1)) h')
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le h'.le).mpr
    ((pointDens_integrable hx hx' r).mono_set fun _ hv => h.trans_lt hv.1)

theorem point_loss (hx : 0 < x) (hx' : 2*x < 1) (r : ℝ) (ht : 0 ≤ t) :
    pointProfile x (r,0) - pointProfile x (r,|r|+t) =
      2 / mass x ^ 2 * ∫ s in (0:ℝ)..t, pointDens x r s := by
  simpa only [add_zero,point_plateau x (abs_abs r).le] using point_difference hx hx' r le_rfl ht

theorem point_loss_scale (hx : 0 < x) (hx' : 2*x < 1) (r : ℝ) (ht : 0 < t) (b : ℝ) :
    (pointProfile x (r,0) - pointProfile x (r,|r|+t)) / t^(1-b) =
      2 / mass x ^ 2 * ∫ s in Ioo (0:ℝ) 1, t^b * pointDens x r (t*s) := by
  have h := intervalIntegral.smul_integral_comp_mul_left
    (a := 0) (b := 1) (pointDens x r) t
  rw [smul_eq_mul,mul_one,mul_zero,intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo] at h
  rw [point_loss hx hx' r ht.le,← h,integral_const_mul,rpow_sub ht,rpow_one]
  field_simp

end Quench.Thermal
end
