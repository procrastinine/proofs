module

public import Kpz.Profile.WaveStepScales
public import Kpz.Profile.WaveStepMiddle
public import Kpz.Profile.WaveStepAverage

/-!
# Sign and size of the mixed sine integral

The two monotone branches have positive weights. Once the argument
at the turning point exceeds π, the portions above 1/3 and 9/8,
respectively, already offset the full possible negative remainder.
-/

@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory FourierTransform SchwartzMap
open scoped Topology ENNReal

namespace Kpz.Profile.Step

open Sine

theorem mixed_sign {z : ℝ} (hz : 0 < z) :
    (1/200) * min z 1 ≤ mixedLimit z ∧ mixedLimit z ≤ min (π-1/200) (7*z) := by
  have hb : 0 ≤ z^3 := by positivity
  have he := mixed_formula hz
  have hm := abs_le.mp (centre_main (z^3))
  have hu : mixedLimit z ≤ π-1/200 := by
    have h₁ := total_upper hb (by norm_num : (0:ℝ)<3*0+2*1) (by norm_num)
    have h₂ := total_upper hb (by norm_num : (0:ℝ)<3*1+2*(-1)) (by norm_num)
    unfold mass at h₁ h₂
    linarith [hm.2,sineIntegral_upper (by positivity : 0 ≤ 4*z^3/27),pi_gt_d2]
  refine ⟨?_,le_min hu ?_⟩
  · rcases le_total (4*z^3/27) π with h|h
    · have h₁ := total_nonneg hb (by norm_num : (0:ℝ) ≤ 0+1)
      linarith [centre_nonneg hb h,total_scale_lower hz,show 0 < min z 1 by positivity]
    linarith [sineIntegral_lower h,hm.1,total_large_lower hb h,min_le_right z (1:ℝ)]
  rcases le_total 1 z with h|h
  · linarith [pi_lt_d2]
  have h₁ := total_small hz h (by norm_num : (0:ℝ)<3*0+2*1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₂ := total_small hz h (by norm_num : (0:ℝ)<3*1+2*(-1))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₃ : z^3 ≤ z := by
    simpa using (pow_le_pow_of_le_one hz.le h (by norm_num : (1:ℕ) ≤ 3))
  linarith [(abs_le.mp (centre_small hb)).2]

/-- A zero frequency contributes its whole mass to the initial step.
Every other frequency contributes a strictly positive amount. -/
def retained (x ω : ℝ) := 1 - 2 * kernel (x / radius ω) / π

lemma retained_atom (x : ℝ) : retained x 0 = 1 := by
  simp [retained,radius_zero,kernel_zero]

lemma retained_eq {x ω : ℝ} (hx : 0 < x) (hω : ω ≠ 0) :
    retained x ω = 2 * mixedLimit (x / radius ω) / π := by
  have h := div_pos hx (radius_pos hω)
  rw [retained,kernel,ite_eq_left h]
  field_simp
  ring

lemma retained_sign {x : ℝ} (hx : 0 < x) (ω : ℝ) :
    (1/400) * (x/(x+radius ω)) ≤ retained x ω ∧ retained x ω ≤ 2-1/400 := by
  by_cases hω : ω = 0
  · rw [hω,retained_atom,radius_zero,add_zero,div_self hx.ne']
    norm_num
  have hr := radius_pos hω
  have hm := mixed_sign (div_pos hx hr)
  have h : x/(x+radius ω) ≤ min (x/radius ω) 1 :=
    le_min (div_le_div_of_nonneg_left hx.le hr (by linarith))
      ((div_le_iff₀ (by positivity)).mpr (by linarith))
  rw [retained_eq hx hω,le_div_iff₀ pi_pos,div_le_iff₀ pi_pos]
  have hp : 0 < x/(x+radius ω) := by positivity
  constructor
  · nlinarith [hm.1,pi_lt_d2]
  linarith [(le_min_iff.mp hm.2).1,pi_lt_d2]

lemma retained_linear {x ω : ℝ} (hx : 0 < x) (hω : ω ≠ 0) :
    retained x ω ≤ (14/π) * x * (radius ω)⁻¹ := by
  have hm := (le_min_iff.mp (mixed_sign (div_pos hx (radius_pos hω))).2).2
  rw [retained_eq hx hω]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm
    (by norm_num : (0:ℝ) ≤ 2)) pi_pos.le).trans_eq (by ring)

end Kpz.Profile.Step
