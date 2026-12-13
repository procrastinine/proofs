module

public import Quench.Three.Spin.Selection

/-!
# The spin profile at zero spatial displacement

The power at short times and the shifted gap at long times can be
seen in the same expression. Comparing times s and 2s isolates the
part of the spectrum with angular frequency at most a multiple of
the inverse observation time.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Magnetic

open Real Modular

variable {s t z : ℝ}

def axisProfile (s : ℝ) := (2*(cosh s-1))^(-(2/15:ℝ))

theorem profile_floor (hs : 0 < s) : s^2 ≤ 2*(cosh s-1) := by
  have he : cosh s = cosh (s/2)^2+sinh (s/2)^2 := by rw [← cosh_two_mul,mul_div_cancel₀ _ two_ne_zero]
  have h := self_le_sinh_iff.mpr (half_pos hs).le
  rw [he]
  nlinarith [cosh_sq_sub_sinh_sq (s/2),pow_le_pow_left₀ (half_pos hs).le h 2]

theorem profile_pos (hs : 0 < s) : 0 < axisProfile s :=
  rpow_pos_of_pos ((sq_pos_of_pos hs).trans_le (profile_floor hs)) _

theorem profile_upper (hs : 0 < s) : axisProfile (2*π*s) ≤ s^(-(4/15:ℝ)) := by
  have h₁ : s ≤ 2*π*s := by nlinarith [pi_gt_three]
  have h₂ := (pow_le_pow_left₀ hs.le h₁ 2).trans (profile_floor (by positivity))
  refine (rpow_le_rpow_of_nonpos (sq_pos_of_pos hs) h₂ (by norm_num : -(2/15:ℝ) ≤ 0)).trans_eq ?_
  rw [← Real.rpow_natCast_mul hs.le]
  norm_num

theorem profile_factor (hs : 0 < s) :
    axisProfile s = exp (-(2/15)*s) * (1-exp (-s))^(-(4/15:ℝ)) := by
  have hp : 0 < 1-exp (-s) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have he : 2*(cosh s-1) = exp s * (1-exp (-s))^2 := by
    rw [cosh_eq,exp_neg]
    field_simp
    ring
  rw [axisProfile,he,Real.mul_rpow (exp_pos _).le (sq_nonneg _),← Real.rpow_natCast_mul hp.le,
    ← Real.exp_mul]
  norm_num
  ring_nf
  exact Or.inl trivial

theorem profile_lower (hs : 0 < s) :
    exp (-(2/15)*s) * s^(-(4/15:ℝ)) ≤ axisProfile s := by
  rw [profile_factor hs]
  have hp : 0 < 1-exp (-s) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  exact mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_nonpos hp (by linarith [add_one_le_exp (-s)]) (by norm_num)) (exp_pos _).le

theorem profile_double (hs : 0 < s) :
    exp (-(2/15)*s) * axisProfile s ≤ 2 * axisProfile (2*s) := by
  have hp : 0 < 1-exp (-s) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have he : 1-exp (-(2*s)) ≤ 2*(1-exp (-s)) := by
    rw [show -(2*s) = -s + -s by ring,exp_add]
    nlinarith [sq_nonneg (1-exp (-s))]
  have hp' : 0 < 1-exp (-(2*s)) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  rw [profile_factor hs,profile_factor (by positivity : 0 < 2*s),← mul_assoc,← exp_add,
    show -(2/15)*s+ -(2/15)*s = -(2/15)* (2*s) by ring, mul_left_comm (2:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  have h := rpow_le_rpow_of_nonpos hp' he (by norm_num : -(4/15:ℝ) ≤ 0)
  rw [Real.mul_rpow (by norm_num) hp.le, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    ← div_eq_inv_mul,div_le_iff₀ (by positivity)] at h
  exact h.trans (by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (rpow_le_self_of_one_le (by norm_num) (by norm_num))
      (by positivity))

def lowScale := exp (-(2/15)*(16*π)) * (16*π)^(-(4/15:ℝ))

theorem lowScale_pos : 0 < lowScale := by unfold lowScale;positivity

theorem profile_scale (hz : z ∈ Set.Ioc (0:ℝ) 1) :
    lowScale * z^(-(4/15:ℝ)) ≤ axisProfile (2*(8*π*z)) := by
  have hz₀ := hz.1
  rw [show 2*(8*π*z)=16*π*z by ring, lowScale,mul_assoc,← Real.mul_rpow (by positivity) hz₀.le]
  refine le_trans ?_ (profile_lower (by positivity : 0 < 16*π*z))
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by
    nlinarith [mul_le_mul_of_nonneg_left hz.2 pi_pos.le])) (by positivity)

variable {w : ℕ → Weights} {u : ℝ}

def timeTerm (v : Weights) (s : ℝ) (a : Label) :=
  v (origin,a) * exp (-s * energy a)

/-- The form of the vacuum row on the positive time axis. -/
def HasProfile (v : Weights) (A : ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → HasSum (timeTerm v s) (A * axisProfile s)

theorem Control.profile (h : Control w u) (hu : 0 ≤ u) (hu' : u < 8/3) :
    ∃ A : ℝ, 0 ≤ A ∧ HasProfile (w 0) A := by
  obtain ⟨A,hA,he⟩ := h.pair hu hu'
  refine ⟨A,hA,fun s hs => ?_⟩
  have hk : Summable (timeTerm (w 0) s) := by
    have ht := (h.summable 0 hs).comp_injective
      (show Function.Injective (fun a : Label => (origin,a)) by simp [Function.Injective])
    simpa only [Function.comp_def,damping,energy_origin,zero_add] using! ht
  suffices hv : ∑' a, timeTerm (w 0) s a = A * axisProfile s by rw [← hv];exact hk.hasSum
  apply Complex.ofReal_injective
  have hx := he s hs 0
  rw [h.spatial_sum hu _ (show 0 < (s:ℂ).re from hs) 0,cos_zero] at hx
  rw [Complex.ofReal_tsum]
  refine Eq.trans ?_ hx
  refine tsum_congr fun a => ?_
  simp [timeTerm,kernel,energy_origin]

theorem charged_cone {a : Label} (ha : ¬a.Neutral) :
    2/15 + |(a.spin:ℝ)| ≤ energy a := by
  rw [energy_eq,Label.spin]
  push_cast
  have h : 1 ≤ (number a.family:ℝ) := by
    obtain ⟨i,m,k⟩ := a
    fin_cases i <;> norm_num [Label.Neutral] at ha
    all_goals norm_num [number]
  rw [← le_sub_iff_add_le',abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) a.left,Nat.cast_nonneg (α := ℝ) a.right]

end Quench.Potts.Three.Magnetic
end
