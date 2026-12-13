module

public import Quench.Thermal.PointDelay
public import Quench.Thermal.PointMode

/-!
# Bounds uniform in the distance between the source and detector
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Real
namespace Quench.Thermal

variable {x u v r t T κ b y : ℝ}


theorem point_at_most_initial (hx : 0 < x) (hx' : 2*x < 1) (t : ℝ) (hr : |u| ≤ |r|) :
    pointProfile x (r,t) ≤ pointProfile x (u,0) := by
  have hs : pointProfile x (r,t) ≤ pointProfile x (r,|r|+0) := by
    rw [add_zero]
    rcases le_total |t| |r| with h|h
    · exact le_of_eq ((point_plateau x h).trans (point_plateau x (abs_abs r).le).symm)
    rw [show pointProfile x (r,t) = pointProfile x (r,|t|) by simp [pointProfile]]
    exact (point_strict hx hx' r).antitoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr h) h
  refine hs.trans ?_
  have he : pointProfile x (u,0) = pointProfile x (u,|u|+0) := by
    rw [add_zero,point_plateau x (abs_abs u).le]
  rw [he,point_delay x r le_rfl,point_delay x u le_rfl]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on (pointDens_integrable hx hx' r)
    (pointDens_integrable hx hx' u) measurableSet_Ioi ?_) (by positivity)
  intro s hs
  have h := mem_Ioi.mp hs
  exact mul_le_mul_of_nonneg_right (shape_anti hx (by positivity) (by linarith))
    (shape_pos x h).le

theorem point_bound (hx : 0 < x) (hx' : 2*x < 1) (r t : ℝ) :
    |pointProfile x (r,t)| ≤ pointProfile x (0,0) := by
  rw [abs_of_pos (point_pos hx hx' _)]
  exact point_at_most_initial hx hx' t (by simp)

theorem point_distance (hx : 0 < x) (hx' : 2*x < 1) (r t : ℝ) :
    |r| * pointProfile x (r,t) ≤ 1 := by
  have hi := point_integrable hx (by linarith) 0
  have h : |r| * pointProfile x (r,t) =
      ∫ _ in Icc (0:ℝ) |r|, pointProfile x (r,t) := by
    rw [setIntegral_const,smul_eq_mul,volume_real_Icc,sub_zero,max_eq_left (abs_nonneg r)]
  rw [h]
  refine le_trans (setIntegral_mono_on (integrableOn_const (by simp))
    hi.integrableOn measurableSet_Icc ?_) ((setIntegral_le_integral hi
      (ae_of_all _ fun _ => (point_pos hx hx' _).le)).trans_eq (point_mass hx (by linarith)))
  intro u hu
  exact point_at_most_initial hx hx' t (by rw [abs_of_nonneg hu.1]; exact hu.2)

theorem sinc_lower {a : ℝ} (ha : |a| ≤ π/2) : 2/π ≤ sinc a := by
  by_cases h : a = 0
  · rw [h,sinc_zero,div_le_iff₀ pi_pos,one_mul]
    exact two_le_pi
  have h₀ := sinc_pos (ha.trans_lt (half_lt_self pi_pos))
  rw [← abs_of_pos h₀,sinc_of_ne_zero h,abs_div,le_div_iff₀ (abs_pos.mpr h)]
  exact mul_abs_le_abs_sin ha

theorem sinc_cos {a : ℝ} (ha : |a| ≤ π/2) : |sinc a - cos a| ≤ |a| := by
  have h : cos a ≤ sinc a := by
    rcases ha.eq_or_lt with h|h
    · have h₀ : cos a = 0 := by rw [← cos_abs,h,cos_pi_div_two]
      rw [h₀]
      exact (div_nonneg (by norm_num) pi_pos.le).trans (sinc_lower ha)
    exact cos_le_sinc h
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  have he := abs_cos_sub_cos_le 0 a
  rw [cos_zero,zero_sub,abs_neg] at he
  exact (sub_le_sub (sinc_le_one a) le_rfl).trans ((le_abs_self _).trans he)

end Quench.Thermal
end
