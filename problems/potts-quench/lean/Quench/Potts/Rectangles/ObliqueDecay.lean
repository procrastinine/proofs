module

public import Quench.Potts.CentreThreshold

/-!
# Damping on a fixed segment of the oblique line from a bare energy gap
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Real Matrix

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {n m : ℕ} {l : ℝ}
  {P : Bulk l} (D : Calibrated C P) (Ω : Vacuum (finRotate n) C) {z : ℂ}

variable (L : RowLine C (finRotate n)) {d Y : ℝ}

/-- The complex height is independent of the circumference and of the
number of powers used in the trace. -/
theorem oblique_height (C : Type*) [Fintype C] (hd : 0 < d) :
    ∃ Y : ℝ, 0 < Y ∧
      exp (π*Y) * (d/4 + penalty C * exp (π*Y)) < d/2 + penalty C := by
  have he : Continuous (fun y : ℝ => exp (π*y) * (d/4 + penalty C * exp (π*y))) := by
    fun_prop
  have h : ∀ᶠ y : ℝ in 𝓝 0,
      exp (π*y) * (d/4 + penalty C * exp (π*y)) < d/2 + penalty C :=
    (he.continuousAt (x := 0)).eventually (gt_mem_nhds (by simp; linarith))
  obtain ⟨y,h₁,h₂⟩ :=
    ((h.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin).exists
  exact ⟨y,h₂,h₁⟩

namespace Calibrated

include D

theorem oblique_loss (hn : 0 < n) (hz : z.re = 1/2) (hy : |z.im| ≤ Y)
    (he : exp (-d/n) ≤ ‖L.bare P z‖^2) :
    n * L.centreLoss P ≤ exp (π*Y) * (d + penalty C * exp (π*Y)) := by
  have hb := Pressure.centre_band_of_re hz
  have h := mul_le_mul_of_nonneg_left (D.middle_loss L hn hz) (Nat.cast_nonneg n)
  rw [mul_left_comm] at h
  have hh := exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy pi_pos.le)
  have hp := sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _)
    (L.reduced_contracts P hn D.count D.ang D.acute hb) (n := 2))
  exact h.trans (mul_le_mul hh ((L.loss_le P hn hb he).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh (penalty_nonneg C))))
    (mul_nonneg (Nat.cast_nonneg _) hp) (exp_pos _).le)

theorem oblique_decay (hd : 0 < d) (hd' : d ≤ 1) :
    ∃ Y : ℝ, 0 < Y ∧ ∀ᶠ n : ℕ in atTop, ∀ L : RowLine C (finRotate n), 2*d ≤ n*L.rate P →
      ∀ z : ℂ, z.re = 1/2 → |z.im| ≤ Y → ‖L.bare P z‖^2 ≤ exp (-(d/4)/n) := by
  obtain ⟨Y,hy,hh⟩ := oblique_height C hd
  refine ⟨Y,hy,?_⟩
  filter_upwards [eventually_gt_atTop 0,D.threshold hd hd',eventually_gap_loss C P hd]
    with n hn hb hm
  intro L hl z hz he
  exact le_of_not_gt fun h => (hm L (hb L hl)).not_ge ((D.oblique_loss L hn hz he h.le).trans hh.le)

end Calibrated

end Quench.Potts
end
