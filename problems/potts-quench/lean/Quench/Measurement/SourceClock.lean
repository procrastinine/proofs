module

public import Quench.Thermal.PointBounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh

/-!
# A time variable adapted to the first arrival
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Real
namespace Quench.Thermal.Source

variable {x r a b t y u v : ℝ}

/-- Squared hyperbolic chord. The same function is applied to
the displacement from the detector and to the elapsed time. -/
def height (r : ℝ) := 2*(cosh r - 1)

/-- Inverse time variable, extended by zero on the negative axis. -/
def age (u : ℝ) := arcosh (1 + max u 0/2)

def speed (u : ℝ) := √(u*(u+4))

@[fun_prop] theorem height_continuous : Continuous height := by unfold height;fun_prop

theorem height_nonneg (r : ℝ) : 0 ≤ height r :=
  mul_nonneg zero_le_two (sub_nonneg.mpr (one_le_cosh _))

@[simp] theorem height_zero : height 0 = 0 := by simp [height]

@[simp] theorem height_abs (r : ℝ) : height |r| = height r := by simp [height]

theorem height_le : height r ≤ height t ↔ |r| ≤ |t| := by
  rw [height,height,mul_le_mul_iff_right₀ zero_lt_two,sub_le_sub_iff_right,cosh_le_cosh]

theorem height_lt : height r < height t ↔ |r| < |t| := by
  rw [height,height,mul_lt_mul_iff_right₀ zero_lt_two,sub_lt_sub_iff_right,cosh_lt_cosh]

@[fun_prop] theorem age_continuous : Continuous age :=
  continuousOn_arcosh.comp_continuous (by fun_prop) fun u =>
    le_add_of_nonneg_right (div_nonneg (le_max_right _ _) zero_le_two)

theorem age_nonneg (u : ℝ) : 0 ≤ age u :=
  arcosh_nonneg (le_add_of_nonneg_right (div_nonneg (le_max_right _ _) zero_le_two))

@[simp] theorem age_zero : age 0 = 0 := by simp [age,arcosh_zero]

@[simp] theorem age_height (r : ℝ) : age (height r) = |r| := by
  rw [age,max_eq_left (height_nonneg _),height,show 1+2*(cosh r-1)/2=cosh |r| by rw [cosh_abs];ring]
  exact arcosh_cosh (abs_nonneg _)

theorem height_age (hu : 0 ≤ u) : height (age u) = u := by
  rw [height,age,max_eq_left hu,cosh_arcosh (by linarith : 1 ≤ 1+u/2)]
  ring

theorem age_lt (hu : 0 ≤ u) : |r| < age u ↔ height r < u := by
  have h := height_lt (r := r) (t := age u)
  rwa [height_age hu,abs_of_nonneg (age_nonneg _),iff_comm] at h

theorem age_le (hu : 0 ≤ u) : |r| ≤ age u ↔ height r ≤ u := by
  have h := height_le (r := r) (t := age u)
  rwa [height_age hu,abs_of_nonneg (age_nonneg _),iff_comm] at h

@[fun_prop] theorem speed_continuous : Continuous speed := by unfold speed;fun_prop

theorem speed_pos (hu : 0 < u) : 0 < speed u := sqrt_pos.mpr (by positivity)

theorem age_deriv (hu : 0 < u) : HasDerivAt age (speed u)⁻¹ u := by
  have hd := (hasDerivAt_arcosh (show 1+u/2 ∈ Ioi (1:ℝ) by rw [mem_Ioi];linarith)).comp u
    (((hasDerivAt_id' u).div_const 2).const_add 1)
  have h : (√((1+u/2)^2-1))⁻¹*(1/2) = (speed u)⁻¹ := by
    have he : (1+u/2)^2-1 = u*(u+4)/2^2 := by ring
    rw [he,sqrt_div (by positivity),sqrt_sq zero_le_two,speed,inv_div]
    ring
  rw [h] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hu] with v hv
  simp [age,max_eq_left hv.le]

/-- Loss for a single source a signed distance `r` from the detector. -/
def loss (x r u : ℝ) :=
  pointProfile x (r,0) - pointProfile x (r,age u)

theorem loss_zero (x : ℝ) (hu : u ≤ height r) : loss x r u = 0 := by
  have h : |age u| ≤ |r| := by
    rw [abs_of_nonneg (age_nonneg _)]
    rcases le_total 0 u with h|h
    · exact le_of_not_gt fun h' => hu.not_gt ((age_lt h).mp h')
    simp [age,max_eq_right h,arcosh_zero]
  rw [loss,point_plateau x h,sub_self]

theorem loss_continuous (hx : 0 < x) (hx' : 2*x < 1) :
    Continuous (fun p : ℝ × ℝ => loss x p.1 p.2) :=
  ((point_continuous hx hx').comp (continuous_fst.prodMk continuous_const)).sub
    ((point_continuous hx hx').comp (continuous_fst.prodMk (age_continuous.comp continuous_snd)))

theorem loss_nonneg (hx : 0 < x) (hx' : 2*x < 1) (r u : ℝ) :
    0 ≤ loss x r u := sub_nonneg.mpr (point_at_most_initial hx hx' _ le_rfl)

theorem loss_bound (hx : 0 < x) (hx' : 2*x < 1) (r u : ℝ) :
    loss x r u ≤ pointProfile x (0,0) :=
  (sub_le_self _ (point_pos hx hx' _).le).trans
    (point_at_most_initial hx hx' _ (by simp))

end Quench.Thermal.Source
end
