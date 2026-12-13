module

public import Quench.Potts.Rectangles.UniformGibbs
public import Quench.Potts.RowPowers

/-!
# Uniform comparison after removal of the bulk factor in both directions
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Real Matrix

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {n m : ℕ} {l : ℝ}
  {P : Bulk l} (D : Calibrated C P) (Ω : Vacuum (finRotate n) C) {z : ℂ}

variable {a b t u : ℝ}

open Spatial Cubic

variable {k : ℕ} (L : RowLine C (finRotate n))

/-- A common error for every eigenline, with no energy cutoff. -/
def bareError (C : Type*) [Fintype C] (n k : ℕ) : ℝ :=
  (powerConstant * (27/(k:ℝ)^2 + k*(1/(n:ℝ))^3) + k * (bound 0 * (1/(n:ℝ))^3)) *
    exp (penalty C * k / n)

theorem bareError_nonneg (C : Type*) [Fintype C] (n k : ℕ) : 0 ≤ bareError C n k := by
  have := powerConstant_pos
  have := bound_pos 0
  unfold bareError
  positivity

theorem RowLine.square_bare (P : Bulk l) (hl : 0 ≤ l) (hl' : l < π/2) :
    L.square Ω l * ‖Ω.line.bare P (1/2)‖^2 = ‖L.bare P (1/2)‖^2 := by
  rw [L.bare_norm_sq P,Ω.line.bare_norm_sq P,← mul_assoc,L.square_mul Ω P hl hl']

namespace Calibrated

include D

theorem centre_upper (hn : 0 < n) (k : ℕ) :
    (‖L.bare P (1/2)‖^2)^k ≤ exp (penalty C*k/n) := by
  apply TraceBound.power_upper (sq_nonneg _)
  simpa using D.bare_bound L hn centre_band

theorem vacuum_power (hn : 0 < n) (hs : 1/(n:ℝ) ≤ radius 0) (k : ℕ) :
    |(‖Ω.line.bare P (1/2)‖^2)^k - exp (-(k * Ω.line.rate P))| ≤
      k * (bound 0 * (1/(n:ℝ))^3) * exp (penalty C*k/n) := by
  have hv : 0 < ‖Ω.line.bare P (1/2)‖^2 := by
    rw [Ω.line.bare_norm_sq P]
    exact mul_pos (pow_pos (norm_pos_iff.mpr (Ω.reduced_centre P D.ang D.acute)) _) (exp_pos _)
  have he : exp (k * log (‖Ω.line.bare P (1/2)‖^2)) = (‖Ω.line.bare P (1/2)‖^2)^k := by
    rw [exp_nat_mul,exp_log hv]
  have hu : exp (-(k * Ω.line.rate P)) ≤ exp (penalty C*k/n) := by
    rw [exp_le_exp,← mul_neg,mul_comm (penalty C),mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (D.vacuum_rate Ω hn).2 (by positivity)
  have h := exp_difference (le_trans he.le (D.centre_upper Ω.line hn k)) hu
  rw [he,sub_neg_eq_add,← mul_add,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ k)] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (D.vacuum_centre Ω hn hs) (Nat.cast_nonneg _)) (exp_pos _).le)

theorem bare_power (hn : 0 < n) (hs : 1/(n:ℝ) ≤ radius 0) (hk : 1 ≤ k) :
    |(‖L.bare P (1/2)‖^2)^k - exp (-(k * L.rate P))| ≤ bareError C n k := by
  let Ω := ringVacuum C n
  have h₁ := D.power_bound L Ω hn hk
  have h₂ := D.vacuum_power Ω hn hs k
  have h₃ := D.centre_upper Ω.line hn k
  have h₄ : exp (-(k * L.gap Ω l)) ≤ 1 :=
    exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg (by positivity) (L.gap_nonneg Ω D.ang D.acute)))
  have h₅ : exp (-(k * L.rate P)) = exp (-(k * L.gap Ω l)) * exp (-(k * Ω.line.rate P)) := by
    rw [← exp_add,L.gap_eq Ω P]
    congr 1
    ring
  rw [← L.square_bare Ω P D.ang D.acute,mul_pow,h₅,bareError,add_mul]
  refine (abs_sub_le _ (exp (-(k * L.gap Ω l)) * (‖Ω.line.bare P (1/2)‖^2)^k) _).trans
    (add_le_add ?_ ?_)
  · rw [← sub_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (‖Ω.line.bare P (1/2)‖^2)^k)]
    exact mul_le_mul h₁ h₃ (by positivity) ((abs_nonneg _).trans h₁)
  rw [← mul_sub,abs_mul,abs_of_pos (exp_pos _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) h₄).trans h₂

end Calibrated

end Quench.Potts
end
