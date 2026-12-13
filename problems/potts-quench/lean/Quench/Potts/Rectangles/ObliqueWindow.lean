module

public import Quench.Potts.Rectangles.TiltEstimate

/-!
# Control of every line with appreciable weight in either direction
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Real Matrix

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {n m : ℕ} {l : ℝ}
  {P : Bulk l} (D : Calibrated C P) (Ω : Vacuum (finRotate n) C) {z : ℂ}

variable {a b t u : ℝ}

open Spatial

variable {i j : ℕ}

variable (L : RowLine C (finRotate n)) (S : RowSpectrum C n) {w A : ℝ}

open Cubic Interpolation

variable {R ε : ℝ}

namespace Calibrated
include D

theorem small_window (hw : |sinh (π*w)| ≤ 1/4) (hR : 0 < R) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 0 < n → ∀ L : RowLine C (finRotate n),
      (exp (-R/n) ≤ ‖L.bare P (obliquePoint w)‖^2 ∨ n*L.tiltedRate P w ≤ R) →
      L.small P ≤ 8*(K/n) := by
  let B := exp (π*|w|) * (R + penalty C * exp (π*|w|))
  have hb : 0 < B := by have := penalty_nonneg C;unfold B;positivity
  let K := 1+B+2*(R+4)
  have hk : 0 < K := by unfold K;positivity
  refine ⟨K,hk,fun n hn L he => ?_⟩
  have hp : (0:ℝ) < n := by positivity
  have hg : 1/(n:ℝ) ≤ K/n := div_le_div_of_nonneg_right (by unfold K;linarith) hp.le
  rcases he with he|he
  · have hl : n * L.centreLoss P ≤ B :=
      D.oblique_loss L hn (oblique_re w) (by simp) he
    unfold RowLine.small
    refine le_trans (add_le_add le_rfl (min_le_right _ _)) ?_
    rw [← mul_le_mul_iff_right₀ hp,mul_add,mul_one_div,div_self hp.ne',mul_left_comm,
      mul_div_cancel₀ _ hp.ne']
    unfold K
    linarith
  refine D.low_level L (ringVacuum C n) hn hg (.inl ?_)
  rw [le_div_iff₀ hp]
  unfold K
  linarith [D.tilted_lower (ringVacuum C n) L hn hw]

theorem oblique_window (hw : |sinh (π*w)| ≤ 1/4) (hR : 0 < R) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ L : RowLine C (finRotate n),
      (exp (-R/n) ≤ ‖L.bare P (obliquePoint w)‖^2 ∨ n*L.tiltedRate P w ≤ R) →
      0 < ‖L.bare P (obliquePoint w)‖^2 ∧
      |n * log (‖L.bare P (obliquePoint w)‖^2) + n * L.tiltedRate P w| ≤ ε ∧
      n * L.tiltedRate P w ≤ R+ε := by
  obtain ⟨K,hk,h⟩ := D.small_window hw hR
  have ht : Tendsto (fun n : ℕ => n * (bound |w| * (K/(n:ℝ))^3)) atTop (𝓝 0) := by
    have hu := ((small_inverse 1).pow 2).const_mul (bound |w| * K^3)
    rw [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at hu
    refine hu.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    field_simp
  filter_upwards [ht.eventually (gt_mem_nhds he),eventually_gt_atTop 0,
      (small_inverse K).eventually (gt_mem_nhds (radius_pos |w|))] with n ht hn hr
  intro L hl
  have hp : (0:ℝ) < n := by positivity
  obtain ⟨h₀,h₁⟩ := D.oblique_error L hn (by positivity) hr.le (h n hn L hl)
  have hh := (mul_le_mul_of_nonneg_left h₁ hp.le).trans ht.le
  rw [← abs_of_pos hp,← abs_mul,mul_add] at hh
  refine ⟨h₀,hh,?_⟩
  rcases hl with hl|hl
  · have hu := log_le_log (exp_pos _) hl
    rw [log_exp,div_le_iff₀ hp] at hu
    linarith [(abs_le.mp hh).2]
  linarith

end Calibrated

end Quench.Potts
end
