module

public import Quench.Potts.Pressure.PressureMinimum

/-!
# The finite Potts rings determine the centre pressure
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Pressure

open Real Matrix Inversion

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {n : ℕ} {l ε : ℝ}
  {P : Bulk l} (Ω : Vacuum (finRotate n) C) {z w : ℂ}

variable {δ T : ℝ}

theorem lower (P : Bulk l) (hq : q C = (2*cos l)^2) (hl : 0 ≤ l) (hl' : l < π/2)
    {a : ℝ} (ha : a < (P.φ (1/2)).re) :
    ∀ᶠ n : ℕ in atTop, a < log ‖(ringVacuum C n).line.entireValue l (1/2)‖ / n := by
  let ε := ((P.φ (1/2)).re - a)/2
  have he : 0 < ε := half_pos (sub_pos.mpr ha)
  filter_upwards [eventually_middle P hq hl hl' he,eventually_gt_atTop 0] with n hh hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have h := Real.log_nonneg hh
  rw [profile_norm,Real.log_mul (norm_ne_zero_iff.mpr
    ((ringVacuum C n).entire_centre hl hl')) (exp_pos _).ne',log_exp,
    multiplier,show (barrier (1/2)).re = 11/8 by norm_num [barrier_re]] at h
  rw [lt_div_iff₀ hp]
  unfold ε at h
  linarith [mul_lt_mul_of_pos_left ha hp]

theorem upper (P : Bulk l) (hq : q C = (2*cos l)^2) (hl : 0 ≤ l) (hl' : l < π/2)
    {a : ℝ} (ha : (P.φ (1/2)).re < a) :
    ∀ᶠ n : ℕ in atTop, log ‖(ringVacuum C n).line.entireValue l (1/2)‖ / n < a := by
  filter_upwards [(correction_centre_limit C).eventually
    (gt_mem_nhds (sub_pos.mpr ha)),eventually_gt_atTop 0] with n hh hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have h := Real.log_nonpos (norm_nonneg _)
    ((ringVacuum C n).line.reduced_contracts P hn hq hl hl' centre_band)
  rw [RowLine.reduced_norm,Real.log_mul (norm_ne_zero_iff.mpr
    ((ringVacuum C n).entire_centre hl hl')) (exp_pos _).ne',log_exp] at h
  rw [div_lt_iff₀ hp]
  linarith [(div_lt_iff₀ hp).mp hh]

/-- The extensive part of the logarithm follows from inversion in the
open strip and positivity at the middle line. No infinite-volume limit
is needed as a premise. -/
theorem «matches» (P : Bulk l) (hq : q C = (2*cos l)^2) (hl : 0 ≤ l) (hl' : l < π/2) :
    P.Matches C :=
  tendsto_order.2 ⟨fun _ ha => lower P hq hl hl' ha,fun _ ha => upper P hq hl hl' ha⟩

end Quench.Potts.Pressure
end
