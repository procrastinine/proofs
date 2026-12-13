module

public import Quench.Potts.RowMiddle
public import Quench.Potts.RowScale

/-!
# The absolute propagation energy after subtracting the bulk term
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Real Matrix

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {n m : ℕ} {l : ℝ}
  {P : Bulk l} (D : Calibrated C P) (Ω : Vacuum (finRotate n) C) {z : ℂ}

open Cubic

theorem RowLine.log_pair (L : RowLine C (finRotate n)) (P : Bulk l) (z : ℂ) :
    (Complex.log (L.twice P z)).re = log (‖L.bare P z‖^2) := by
  rw [Complex.log_re,twice,norm_mul,norm_pow,L.shift_norm,one_mul]

theorem RowLine.LogRow.centre_error {u : ℝ} {L : RowLine C (finRotate n)}
    (R : L.LogRow P (height u)) (hu : 0 < u) (hu' : u ≤ radius 0) :
    |log (‖L.bare P (1/2)‖^2) + L.rate P| ≤ bound 0 * u^3 := by
  have h := R.cubic (B := 0) le_rfl hu hu' (centre_mem le_rfl)
  rw [stripSin,Interpolation.stripCos,show (π:ℂ)*(1/2) = π/2 by ring,
    Complex.sin_pi_div_two,Complex.cos_pi_div_two,mul_one,mul_zero,sub_zero,R.centre] at h
  have he := (Complex.abs_re_le_norm _).trans h
  rwa [Complex.sub_re,Complex.neg_re,Complex.ofReal_re,L.log_pair,sub_neg_eq_add] at he

namespace Calibrated

include D

theorem bare_centre (L : RowLine C (finRotate n)) (hn : 0 < n) {u : ℝ}
    (hu : 0 < u) (hu' : u ≤ radius 0) (hs : L.small P ≤ 8*u) :
    |log (‖L.bare P (1/2)‖^2) + L.rate P| ≤ bound 0 * u^3 := by
  have hw : L.Window P (height u) :=
    ⟨hn,D.count,D.ang,D.acute,D.extend,by linarith [height_ge hu hu'],
      (mul_le_mul_of_nonneg_right hs (exp_pos _).le).trans (scale hu)⟩
  obtain ⟨R⟩ := hw.log_row
  exact R.centre_error hu hu'

theorem vacuum_centre (hn : 0 < n) (hs : 1/(n:ℝ) ≤ radius 0) :
    |log (‖Ω.line.bare P (1/2)‖^2) + Ω.line.rate P| ≤ bound 0 * (1/(n:ℝ))^3 :=
  D.bare_centre Ω.line hn (by positivity) hs
    (D.low_level Ω.line Ω hn le_rfl (Or.inl (by rw [RowLine.gap_self];positivity)))

end Calibrated

end Quench.Potts
end
