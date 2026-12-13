module

public import Quench.Potts.Rectangles.ObliqueVacuum

/-!
# Thermal control of the tilted propagation energy and the positive transform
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

variable {d Y : ℝ}

theorem cosh_small (hw : |sinh (π*w)| ≤ 1/4) : cosh (π*w) ≤ 2 := by
  have h := sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/4) |>.2 hw
  rw [sq_abs] at h
  nlinarith [cosh_sq (π*w)]

namespace Calibrated

include D

theorem tilted_lower (hn : 0 < n) (hw : |sinh (π*w)| ≤ 1/4) :
    n * L.gap Ω l / 2 - 4 ≤ n * L.tiltedRate P w := by
  have h₀ := mul_nonneg (Nat.cast_nonneg n) (L.gap_nonneg Ω D.ang D.acute)
  have hp : (0:ℝ) < n := by positivity
  have hv := (le_div_iff₀ hp).mp (D.vacuum_rate Ω hn).2
  have he := penalty_le D.count
  have hh : n*L.gap Ω l - 3/2 ≤ n*L.rate P := by
    rw [L.gap_eq Ω P]
    linarith
  have hs : |n*L.momentum| ≤ 2*(n*L.gap Ω l+3/2) := by
    refine (L.momentum_bound Ω hn D.count D.ang D.acute).trans ?_
    exact mul_le_mul (by linarith [pi_lt_four]) (add_le_add le_rfl he)
      (add_nonneg h₀ (penalty_nonneg C)) (by norm_num)
  have hi : -(sinh (π*w)*(n*L.momentum)) ≤ (1/4)*(2*(n*L.gap Ω l+3/2)) :=
    (neg_le_abs (sinh (π*w)*(n*L.momentum))).trans (by
      rw [abs_mul]
      exact mul_le_mul hw hs (abs_nonneg _) (by norm_num))
  have h₁ := mul_le_mul_of_nonneg_left hh (cosh_pos (π*w)).le
  have h₂ := mul_le_mul_of_nonneg_right (one_le_cosh (π*w)) h₀
  unfold RowLine.tiltedRate
  linarith [cosh_small hw]

theorem tilted_floor (hn : 0 < n) (hw : |sinh (π*w)| ≤ 1/4) :
    -4 ≤ n * L.tiltedRate P w := by
  refine le_trans ?_ (D.tilted_lower (ringVacuum C n) L hn hw)
  linarith [mul_nonneg (Nat.cast_nonneg n)
    (L.gap_nonneg (ringVacuum C n) D.ang D.acute)]

theorem tilted_weight (hn : 0 < n) (hw : |sinh (π*w)| ≤ 1/4)
    (ha : 0 ≤ A) :
    exp (-A * (n * L.tiltedRate P w)) ≤ exp (4*A) *
      exp (-(A/2*n * L.gap (ringVacuum C n) l)) := by
  rw [← exp_add,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left (D.tilted_lower (ringVacuum C n) L hn hw) ha]

theorem oblique_upper (h : BoundedHeat C l) (ha : 0 < A) :
    ∃ U : ℝ, 0 < U ∧ ∀ n : ℕ, 0 < n → ∀ S : RowSpectrum C n,
      ∀ w : ℝ, |sinh (π*w)| ≤ 1/4 → S.oblique P A w ≤ U := by
  obtain ⟨K,hK,hk⟩ := h _ (half_pos ha)
  refine ⟨exp (4*A) * K,by positivity,?_⟩
  intro n hn S w hw
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hk n (A/2*n) le_rfl) (exp_pos _).le)
  rw [heatSize,S.heat_trace (ringVacuum C n) l _,mul_sum,RowSpectrum.oblique]
  exact sum_le_sum fun i _ => D.tilted_weight (S.line i) hn hw ha.le

end Calibrated

end Quench.Potts
end
