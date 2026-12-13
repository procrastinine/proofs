module

public import Quench.Potts.Marks.Translation

/-!
# Damping the spatial averaging error

Removing the same number of powers from the two time arcs pays for
the spatial error of replacing a local spin by a short block average.
All constants below are independent of the circumference, the spin
and the particular calibrated critical point.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.RowSpectrum

open Real SpinTorus

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {n k t : ℕ} {l : ℝ} {P : Bulk l} (D : Calibrated C P)

def phaseScale := 64 * chordBound * exp (3/2)^2

theorem phaseScale_pos : 0 < phaseScale := by
  unfold phaseScale
  have := chordBound_pos
  positivity

theorem square_approximation {x y : ℂ} {r : ℝ}
    (hr : 0 ≤ r) (h : ‖x-y‖ ≤ r*‖x‖) :
    ‖x‖^2 ≤ ‖y‖^2 + 2*r*‖x‖^2 := by
  have h₁ := (norm_sub_norm_le x y).trans h
  rcases le_total ‖x‖ ‖y‖ with h₂|h₂
  · exact (pow_le_pow_left₀ (norm_nonneg x) h₂ 2).trans
      (le_add_of_nonneg_right (by positivity))
  have h₃ := mul_le_mul h₁ (add_le_add le_rfl h₂)
    (show 0 ≤ ‖x‖+‖y‖ by positivity) (by positivity)
  linarith

variable (S : RowSpectrum C n)

local notation "X" => (Fin n → C)

include D

theorem short_base (i : X) (hn : 0 < n) (ht : t ≤ n) :
    S.base P i ^ t ≤ exp (3/2) := by
  refine (D.centre_upper (S.line i) hn t).trans (exp_le_exp.mpr ?_)
  rw [div_le_iff₀ (by positivity)]
  exact mul_le_mul (penalty_le D.count) (Nat.cast_le.mpr ht) (by positivity) (by positivity)

theorem short_chord (i : X) (hn : 0 < n) (ht : t ≤ n) :
    (t:ℝ) * S.base P i ^ t * chord (S.line i) ≤ 2 * chordBound * exp (3/2) := by
  let Ω := ringVacuum C n
  have he : (‖Ω.line.bare P (1/2)‖^2)^t ≤ exp (3/2) := by
    refine (D.centre_upper Ω.line hn t).trans (exp_le_exp.mpr ?_)
    rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul (penalty_le D.count) (Nat.cast_le.mpr ht) (by positivity) (by positivity)
  rw [base, ← (S.line i).square_bare Ω P D.ang D.acute, mul_pow]
  have h := mul_le_mul (chord_damped D (S.line i) Ω hn ht) he
    (by positivity) (mul_nonneg (by norm_num) chordBound_pos.le)
  exact le_trans (le_of_eq (by ring)) h

theorem damped_pair (i j : X) (ht : 0 < t) (hn : t ≤ n) (hk : phaseScale * k ≤ t) :
    (S.base P i^t * S.base P j^t) *
      (2 * (k * (chord (S.line i) + chord (S.line j)))) ≤ 1/8 := by
  have hp := ht.trans_le hn
  have h (i j : X) :=
    mul_le_mul (S.short_chord D i hp hn) (S.short_base D j hp hn)
      (pow_nonneg (S.base_nonneg P _) _) (by have := chordBound_pos; positivity)
  have h₁ := mul_le_mul_of_nonneg_right (h i j) (Nat.cast_nonneg (α := ℝ) k)
  have h₂ := mul_le_mul_of_nonneg_right (h j i) (Nat.cast_nonneg (α := ℝ) k)
  rw [← mul_le_mul_iff_right₀ (show 0 < (t:ℝ) by positivity)]
  unfold phaseScale at hk
  linarith

variable [NeZero n]

theorem damped_entry (f : C → ℝ) (i j : X) (ht : 0 < t) (hn : t ≤ n) (hk' : 0 < k)
    (hk : phaseScale * k ≤ t) :
    S.base P i^t * S.base P j^t * ‖S.spin f i j‖^2 ≤
      S.base P i^t * S.base P j^t * ‖S.entry (Heat.sample k f) i j‖^2 +
        1/8 * ‖S.spin f i j‖^2 := by
  have h := square_approximation
    (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (chord_nonneg _) (chord_nonneg _)))
      (S.spin_approximation f i j hk')
  refine (mul_le_mul_of_nonneg_left h (mul_nonneg (pow_nonneg (S.base_nonneg P i) t)
    (pow_nonneg (S.base_nonneg P j) t))).trans ?_
  rw [mul_add, ← mul_assoc (S.base P i^t * S.base P j^t) (2*_)]
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (S.damped_pair D i j ht hn hk) (sq_nonneg _))

end Quench.Potts.RowSpectrum
