module

public import Quench.Thermal.LateUniform
public import Quench.Thermal.SineSign

/-!
# Sign changes after a quench with nonzero momentum

A lower bound on the amplitude rules out accidental extinction of
the oscillating tail at any nonzero momentum. Each period adds a
pair of points bracketing a zero of the exact thermal response.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Real
namespace Quench.Thermal

variable {x u v r t T κ b y : ℝ}


def oscSin (x κ : ℝ) := 1/(κ*x) + lateSin x κ

theorem lateWave_osc (hk : κ ≠ 0) (x t : ℝ) :
    lateWave x κ t = lateCos x κ * cos (κ*t) + oscSin x κ * sin (κ*t) := by
  rw [lateWave,front_eq hk,oscSin,div_mul_eq_div_div]
  ring

theorem oscillation_linear (hx : 0 < x) (hx' : x < 1) (hk : κ ≠ 0) :
    1 ≤ κ^2 * lateCos x κ + κ*x * oscSin x κ := by
  have h := edgeSin_sign hx hx' κ
  rw [← (late_coefficients hx κ).2] at h
  rw [oscSin,mul_add (κ*x),mul_div_cancel₀ _ (mul_ne_zero hk hx.ne')]
  linarith

theorem oscillation_amplitude (hx : 0 < x) (hx' : x < 1) (hk : κ ≠ 0) :
    1 ≤ κ^2*(x^2+κ^2)*(lateCos x κ^2 + oscSin x κ^2) := by
  have h := pow_le_pow_left₀ zero_le_one (oscillation_linear hx hx' hk) 2
  rw [one_pow] at h
  exact h.trans (by nlinarith only [sq_nonneg (κ^2 * oscSin x κ - κ*x * lateCos x κ)])

theorem lateWave_half_period (hk : κ ≠ 0) (x t : ℝ) :
    lateWave x κ (t+π/|κ|) = -lateWave x κ t := by
  have h : cos (κ*(π/|κ|)) = -1 ∧ sin (κ*(π/|κ|)) = 0 := by
    rcases lt_or_gt_of_ne hk with h|h
    · rw [abs_of_neg h,div_neg,mul_neg,mul_div_cancel₀ _ hk]
      simp
    rw [abs_of_pos h,mul_div_cancel₀ _ hk]
    simp
  rw [lateWave_osc hk,lateWave_osc hk,mul_add,cos_add,sin_add,h.1,h.2]
  ring

theorem lateWave_positive (hx : 0 < x) (hx' : x < 1) (hk : κ ≠ 0) :
    ∃ s, 0 < lateWave x κ s := by
  by_cases ha : 0 < lateCos x κ
  · exact ⟨0,by simpa [lateWave_osc hk] using ha⟩
  have hb : oscSin x κ ≠ 0 := by
    intro he
    have h := oscillation_linear hx hx' hk
    rw [he,mul_zero,add_zero] at h
    linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg κ) (not_lt.mp ha)]
  have he : lateWave x κ (π/2/κ) = oscSin x κ := by
    rw [lateWave_osc hk,mul_div_cancel₀ _ hk]
    simp
  rcases lt_or_gt_of_ne hb with h|h
  · exact ⟨π/2/κ+π/|κ|,by rw [lateWave_half_period hk,he]; exact neg_pos.mpr h⟩
  exact ⟨_,he.symm ▸ h⟩

theorem profile_oscillation (hx : 0 < x) (hx' : x < 1) (hk : κ ≠ 0) :
    ∃ s : ℝ, ∀ᶠ n : ℕ in atTop,
      let u := s + (n:ℝ)*(2*π/|κ|)
      0 < profile x (κ,u) ∧ profile x (κ,u+π/|κ|) < 0 := by
  let P := π/|κ|
  have hp : 0 < P := div_pos pi_pos (abs_pos.mpr hk)
  obtain ⟨s,hs⟩ := lateWave_positive hx hx' hk
  let L (n : ℕ) := s + (n:ℝ)*(2*π/|κ|)
  have ht : Tendsto L atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const
      (by positivity))
  have ht' : Tendsto (fun n => L n + P) atTop atTop :=
    tendsto_atTop_add_const_right _ _ ht
  have he (n : ℕ) : lateWave x κ (L n) = lateWave x κ s := by
    induction n with
    | zero => simp [L]
    | succ n ih =>
      rw [show L (n+1) = L n+π/|κ|+π/|κ| by simp only [L,Nat.cast_add,Nat.cast_one]; ring,
        lateWave_half_period hk,lateWave_half_period hk,ih,neg_neg]
  have h := profile_late_remainder hx hx' (fun _ => κ)
  have hm := mass_pos hx hx'
  refine ⟨s,?_⟩
  filter_upwards [(h.comp ht).eventually (lt_mem_nhds (neg_neg_of_pos hs)),
    (h.comp ht').eventually (gt_mem_nhds hs)] with n hn hn'
  change -lateWave x κ s < mass x^2/4 * exp (x*L n) * profile x (κ,L n) -
    lateWave x κ (L n) at hn
  change mass x^2/4 * exp (x*(L n+π/|κ|)) * profile x (κ,L n+π/|κ|) -
    lateWave x κ (L n+π/|κ|) < lateWave x κ s at hn'
  rw [he] at hn
  rw [lateWave_half_period hk,he] at hn'
  constructor
  · exact pos_of_mul_pos_right (show 0 < mass x^2/4 * exp (x*L n) * profile x (κ,L n)
      by linarith) (by positivity)
  exact neg_of_mul_neg_right (show mass x^2/4 * exp (x*(L n+P)) * profile x (κ,L n+P) < 0
    by change mass x^2/4 * exp (x*(L n+P)) * profile x (κ,L n+P) - -lateWave x κ s <
         lateWave x κ s at hn'; linarith) (by positivity)

theorem profile_zeros (hx : 0 < x) (hx' : x < 1) (hk : κ ≠ 0) (T : ℝ) :
    ∃ t, T < t ∧ profile x (κ,t) = 0 := by
  obtain ⟨s,hs⟩ := profile_oscillation hx hx' hk
  let L (n : ℕ) := s + (n:ℝ)*(2*π/|κ|)
  have ht : Tendsto L atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const
      (by positivity))
  obtain ⟨n,hn,hn'⟩ := (hs.and (ht.eventually (eventually_gt_atTop T))).exists
  have hp : L n ≤ L n + π/|κ| := le_add_of_nonneg_right (by positivity)
  obtain ⟨t,ht',he⟩ := intermediate_value_Icc' hp
    (profile_trace hx hx' κ).continuous.continuousOn ⟨hn.2.le,hn.1.le⟩
  exact ⟨t,hn'.trans_le ht'.1,he⟩

end Quench.Thermal
end
