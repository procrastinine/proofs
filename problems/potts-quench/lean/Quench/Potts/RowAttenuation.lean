module

public import Quench.Potts.RowCentre
public import Quench.Potts.Analytic.CentreLoss

/-!
# Loss of modulus before and after removal of the boundary correction
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Real Matrix

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {n m : ℕ} {l : ℝ}
  {P : Bulk l} (D : Calibrated C P) (Ω : Vacuum (finRotate n) C) {z : ℂ}

variable (L : RowLine C (finRotate n)) {d Y : ℝ}

def penalty (C : Type*) [Fintype C] := (q C-1)/2

theorem penalty_nonneg (C : Type*) [Fintype C] [Nonempty C] : 0 ≤ penalty C :=
  div_nonneg (sub_nonneg.mpr Inversion.one_le_q) (by norm_num)

omit [DecidableEq C] [Nonempty C] in
theorem penalty_le (hq : q C = (2*cos l)^2) : penalty C ≤ 3/2 := by
  unfold penalty
  linarith [Inversion.q_le hq]

theorem correction_size (C : Type*) [Fintype C] [Nonempty C]
    (hn : 0 < n) (hz : z ∈ band) :
    2 * (correction C n z).re ≤ penalty C * exp (π*|z.im|) / n := by
  have hc := penalty_nonneg C
  unfold penalty at hc ⊢
  have hd : 2*(n:ℝ) ≤ ‖(↑(2*(n:ℝ)):ℂ)+stripSin z‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.add_re,Complex.ofReal_re]
    exact le_add_of_nonneg_right (stripSin_re hz)
  refine (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [correction,norm_mul,norm_div,Complex.norm_of_nonneg hc]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (div_le_div₀ (exp_pos _).le (stripSin_norm _) (by positivity) hd) hc)
    (by norm_num : (0:ℝ) ≤ 2)) ?_
  exact le_of_eq (by field_simp)

omit [Nonempty C] in
theorem RowLine.bare_norm_sq (P : Bulk l) (z : ℂ) :
    ‖L.bare P z‖^2 = ‖L.reduced P z‖^2 * exp (2*(correction C n z).re) := by
  rw [L.bare_reduced P,norm_mul,Complex.norm_exp,mul_pow,← exp_nat_mul,Nat.cast_ofNat]

omit [Nonempty C] in
theorem RowLine.reduced_norm_sq (P : Bulk l) (z : ℂ) :
    ‖L.reduced P z‖^2 = ‖L.bare P z‖^2 * exp (-(2*(correction C n z).re)) := by
  rw [L.bare_norm_sq P, mul_assoc,← exp_add, add_neg_cancel,exp_zero,mul_one]

theorem RowLine.loss_le (P : Bulk l) (hn : 0 < n) (hz : z ∈ band)
    (h : exp (-d/n) ≤ ‖L.bare P z‖^2) :
    n * (1-‖L.reduced P z‖^2) ≤ d + penalty C * exp (π*|z.im|) := by
  have hc := (le_div_iff₀ (by positivity)).mp (correction_size C hn hz)
  have hu := mul_le_mul_of_nonneg_right h (exp_pos (-(2*(correction C n z).re))).le
  rw [← L.reduced_norm_sq P,← exp_add] at hu
  have hs := (add_one_le_exp _).trans hu
  have he := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg n)
  rw [add_mul,add_mul,div_mul_cancel₀ _ (by positivity)] at he
  linarith

include D in
theorem Calibrated.bare_bound (hn : 0 < n) (hz : z ∈ band) :
    ‖L.bare P z‖^2 ≤ exp (penalty C * exp (π*|z.im|) / n) := by
  rw [L.bare_norm_sq P]
  exact (mul_le_of_le_one_left (exp_pos _).le (pow_le_one₀ (norm_nonneg _)
    (L.reduced_contracts P hn D.count D.ang D.acute hz) (n := 2))).trans
      (exp_le_exp.mpr (correction_size C hn hz))

include D in
theorem Calibrated.middle_loss (hn : 0 < n) (hz : z.re = 1/2) :
    L.centreLoss P ≤ exp (π*|z.im|) * (1-‖L.reduced P z‖^2) :=
  Pick.centre_loss
    (fun _ h => (L.reduced_diff P hn (band_of_open h)).differentiableWithinAt)
    (fun _ h => L.reduced_contracts P hn D.count D.ang D.acute (band_of_open h)) hz

end Quench.Potts
end
