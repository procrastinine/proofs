module

public import Quench.Potts.RowAttenuation

/-!
# A positive scaled energy gives strict decay at the square point
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Real Matrix

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {n m : ℕ} {l : ℝ}
  {P : Bulk l} (D : Calibrated C P) (Ω : Vacuum (finRotate n) C) {z : ℂ}

variable (L : RowLine C (finRotate n)) {d Y : ℝ}

open Cubic

theorem small_inverse (A : ℝ) : Tendsto (fun n : ℕ => A/(n:ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

theorem cubic_vanish :
    Tendsto (fun n : ℕ => n * (bound 0 * (1/(n:ℝ))^3)) atTop (𝓝 0) := by
  have ht := ((small_inverse 1).pow 2).const_mul (bound 0)
  rw [zero_pow (by decide : (2:ℕ)≠0),mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  field_simp

include D in
theorem Calibrated.threshold (hd : 0 < d) (hd' : d ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ L : RowLine C (finRotate n), 2*d ≤ n*L.rate P →
      ‖L.bare P (1/2)‖^2 ≤ exp (-d/n) := by
  filter_upwards [eventually_gt_atTop 0, (small_inverse 1).eventually
    (gt_mem_nhds (radius_pos 0)),cubic_vanish.eventually (gt_mem_nhds hd)]
    with n hn hr hc
  intro L hL
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  by_contra! he
  have hs : L.small P ≤ 8*(1/(n:ℝ)) := by
    have ht := L.loss_le P hn centre_band he.le
    rw [show (1/2:ℂ).im = 0 by norm_num,abs_zero,mul_zero,exp_zero,mul_one] at ht
    change n * L.centreLoss P ≤ _ at ht
    unfold RowLine.small
    refine le_trans (add_le_add le_rfl (min_le_right _ _)) ?_
    rw [← mul_le_mul_iff_right₀ hp, mul_add, mul_one_div, div_self hp.ne',
      mul_left_comm, mul_one_div, div_self hp.ne']
    linarith [penalty_le D.count]
  have h := abs_le.mp (D.bare_centre L hn (by positivity) hr.le hs)
  have ht := mul_le_mul_of_nonneg_left h.2 hp.le
  have hx := log_lt_log (exp_pos _) he
  rw [log_exp,div_lt_iff₀ hp] at hx
  linarith

/-- A square-point bound on the uncorrected pair translates to a loss
for the contractive row. The finite correction must be kept at this scale. -/
theorem eventually_gap_loss (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C]
    (P : Bulk l) (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, ∀ L : RowLine C (finRotate n),
      ‖L.bare P (1/2)‖^2 ≤ exp (-d/n) →
        d/2 + penalty C < n*L.centreLoss P := by
  let u (n : ℕ) := d/n + 2*penalty C/(2*n+1)
  have hv : Tendsto (fun n : ℕ => (2*(n:ℝ)+1)) atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ => show (n:ℝ) ≤ 2*n+1 by linarith [Nat.cast_nonneg (α := ℝ) n]) tendsto_natCast_atTop_atTop
  have hu : Tendsto u atTop (𝓝 0) := by
    simpa [u] using (small_inverse d).add
      ((tendsto_const_nhds (x := 2*penalty C)).div_atTop hv)
  have ha : Tendsto (fun n : ℕ => (n:ℝ)*u n) atTop (𝓝 (d+penalty C)) := by
    have h := (tendsto_const_nhds (x := d+penalty C)).sub
      ((tendsto_const_nhds (x := penalty C)).div_atTop hv)
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    dsimp [u]
    field_simp
    ring
  have hh : Tendsto (fun n => n*u n/(u n+1)) atTop (𝓝 (d+penalty C)) := by
    simpa using! ha.div (hu.add_const 1) (by norm_num)
  filter_upwards [hh.eventually (lt_mem_nhds (show d/2+penalty C < d+penalty C by linarith)),
    eventually_gt_atTop 0] with n hh' hn
  intro L he
  have hp := penalty_nonneg C
  have h0 : 0 < u n + 1 := by unfold u; positivity
  have ht : ‖L.reduced P (1/2)‖^2 ≤ exp (-(u n)) := by
    rw [L.reduced_norm_sq P,correction_centre]
    refine (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans_eq ?_
    rw [← exp_add]
    unfold u penalty
    ring_nf
  have hb := (one_div_le_one_div_of_le h0 (add_one_le_exp _))
  rw [one_div,one_div,← Real.exp_neg] at hb
  refine lt_of_lt_of_le hh' ?_
  change n*u n/(u n+1) ≤ n * (1-‖L.reduced P (1/2)‖^2)
  rw [mul_div_assoc,div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have h₁ : (u n + 1) * (u n + 1)⁻¹ = 1 := mul_inv_cancel₀ h0.ne'
  linarith

end Quench.Potts
end
