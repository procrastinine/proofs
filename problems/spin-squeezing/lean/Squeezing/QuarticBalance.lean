module

public import Squeezing.CubicLift

@[expose] public section

/-!
# The balance required for a successful quartic readout

If the quartic coefficient has not completed its first elementary
rotation, the cubic part of the lifted phase is determined by the
cancellation of the leading sine error. The linear part can complete
arbitrarily many rotations.
-/

noncomputable section
namespace Squeezing.ChargeWave
open ChainOperators Conjecture

variable {N : ℕ} {a c t m L δ x : ℝ}

theorem angle_sub_triple {v w u : ℝ} (he : w - 3*v = 2*u)
    (hu : 0 ≤ u) (hs : 2*u ≤ 1) (hh : |angle w - 3*angle v| ≤ 1/2) :
    |angle w-3*angle v| = u := by
  have h3 : phase (2*(3*angle v)) = phase (3*v) := by
    rw [mul_left_comm]
    simpa only [Nat.cast_ofNat,angle_phase] using
      (phase_mul_nat 3 (2*angle v)).trans
        ((congrArg (fun z : ℂ => z^3) (angle_phase v)).trans (phase_mul_nat 3 v).symm)
  have hr : phase (2*(angle w - 3*angle v - u)) = 1 := by
    apply mul_right_cancel₀ (show phase (2*(3*angle v+u)) ≠ 0 from Complex.exp_ne_zero _)
    rw [←phase_add,show 2*(angle w-3*angle v-u)+2*(3*angle v+u) = 2*angle w by ring,
      one_mul,mul_add,phase_add,h3,←phase_add,angle_phase,show 3*v+2*u=w by linarith]
  have hbound : |angle w - 3*angle v - u| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2]
  rw [sub_eq_zero.mp (angle_eq_zero hr hbound),abs_of_nonneg hu]

theorem Fit.balance (h : Fit N (wave (fun r => a*r^2+c*r^4) t) δ m L)
    (hN : 10^10 ≤ N) (hc : 0 ≤ 8*t*c) (hu : 6*(8*t*c) ≤ 2)
    (hd : δ ≤ 1/10^36) (hx : x = m/(2*L)) :
    x^4 ≤ 10^10*δ ∧ |12*(8*t*c)*m^3 - 4*x^3| ≤ 33*(10^10*δ*x) := by
  have hd' : δ ≤ 1/10^12 := by linarith
  have hn : 0 < N := by omega
  obtain ⟨hm,hL,_,_⟩ := h.control hn hd'
  have hx0 : 0 < x := by rw [hx]; positivity
  let p (z : ℝ) := t*((a*(z+1)^2+c*(z+1)^4)-(a*(z-1)^2+c*(z-1)^4))
  have hv : x^4 ≤ 10^10*δ ∧ |(|angle (p (3*m))-3*angle (p m)|-4*x^3)|
      ≤ 33*(10^10*δ*x) := by rw [hx]; exact h.quartic_angles hn hd'
  have hs : x ≤ 1/10^6 := by
    apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by norm_num)
    linarith only [hv.1,hd]
  have hh : |angle (p (3*m))-3*angle (p m)| ≤ 1/2 := by
    have h3 := pow_le_pow_left₀ hx0.le hs 3
    linarith only [(abs_le.mp hv.2).2,h3,hs,mul_le_mul_of_nonneg_right hd hx0.le]
  have hl := h.unwrapped hN hc hu hx hs
  have ha := angle_sub_triple (u:=12*(8*t*c)*m^3) (by unfold p; ring) (by positivity)
    (by linarith only [hl]) hh
  rw [←ha]
  exact hv

theorem Fit.shear (h : Fit N (wave (fun r => a*r^2+c*r^4) t) δ m L)
    (hN : 10^10 ≤ N) (ha : 0 ≤ 4*t*a) (hc : 0 ≤ 8*t*c) (hu : 6*(8*t*c) ≤ 2)
    (hd : δ ≤ 1/10^36) (hx : x = m/(2*L)) :
    x ≤ 4*t*a*m ∧ 12*(8*t*c)*m^3 ≤ 10^6*Real.sqrt δ*x := by
  have hd' : δ ≤ 1/10^12 := by linarith
  have hn : 0 < N := by omega
  obtain ⟨hm,hL,_,_⟩ := h.control hn hd'
  have hx0 : 0 < x := by rw [hx]; positivity
  obtain ⟨h4,h3⟩ := h.balance hN hc hu hd hx
  have hδ : 0 ≤ δ := by linarith only [h4,pow_nonneg hx0.le 4]
  have hd2 : Real.sqrt δ ≤ 1/10^18 := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by norm_num)
    rw [Real.sq_sqrt hδ]
    linarith
  have h2 : x^2 ≤ 10^5*Real.sqrt δ := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    rw [mul_pow,Real.sq_sqrt hδ,←pow_mul]
    norm_num at h4 ⊢
    exact h4
  have hr : 12*(8*t*c)*m^3 ≤ 10^6*Real.sqrt δ*x := by
    have hp := mul_le_mul_of_nonneg_left hd2 (Real.sqrt_nonneg δ)
    rw [←sq,Real.sq_sqrt hδ] at hp
    linarith only [(abs_le.mp h3).2,mul_le_mul_of_nonneg_right h2 hx0.le,
      mul_le_mul_of_nonneg_right hp hx0.le,show 0 ≤ Real.sqrt δ*x by positivity]
  refine ⟨?_,hr⟩
  have hmin : 1 ≤ m := by
    have hn' : 100000 ≤ Real.sqrt N := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      norm_num
      exact_mod_cast hN
    linarith [h.low]
  have hc' : 8*t*c*(m^3+m) ≤ x/4 := by
    have hq : m ≤ m^3 := by simpa using pow_le_pow_right₀ hmin (by decide : 1 ≤ 3)
    linarith only [hr,mul_le_mul_of_nonneg_right hd2 hx0.le,
      mul_le_mul_of_nonneg_left hq hc,hx0]
  have hl := (abs_le.mp h.center).1
  rw [cubic_chord] at hl
  have hd0 : distance (cubic (4*t*a) (8*t*c) m) ≤ cubic (4*t*a) (8*t*c) m := by
    apply le_trans (show distance (cubic (4*t*a) (8*t*c) m) ≤
      |cubic (4*t*a) (8*t*c) m| from Real.norm_exp_I_mul_ofReal_sub_one_le)
    exact le_of_eq (abs_of_nonneg (by unfold cubic; positivity))
  apply (mul_le_mul_iff_of_pos_left hL).mp
  have he := (eq_div_iff (by positivity : 2*L ≠ 0)).1 hx
  unfold cubic at hd0 hl
  linarith only [he,hm,hl,mul_le_mul_of_nonneg_left hd0 hL.le,
    mul_le_mul_of_nonneg_left hc' hL.le,mul_le_mul_of_nonneg_right hd' hm.le]

end Squeezing.ChargeWave
