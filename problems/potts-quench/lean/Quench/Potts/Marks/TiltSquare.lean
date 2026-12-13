module

public import Quench.Potts.Rectangles.TiltAny
public import Quench.Potts.Marks.Spectrum

/-!
# A positive square comparison at small real tilt

Schwarz--Pick controls the loss at the centre by twice the loss
at a nearby tilted point. On every eigenline a tilted power is
therefore bounded by a constant times a shorter square power plus
an exponentially small error, including lines on which the square
transfer is singular.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.RowSpectrum

open Real

variable {C : Type*} [Fintype C] [DecidableEq C] {n k m : ℕ}
  {l w B : ℝ} {P : Bulk l} (S : RowSpectrum C n)

def tiltBase (P : Bulk l) (w : ℝ) (i : Fin n → C) :=
  ‖(S.line i).bare P (obliquePoint w)‖^2

theorem tilt_nonneg (P : Bulk l) (w : ℝ) (i : Fin n → C) :
    0 ≤ S.tiltBase P w i := sq_nonneg _

theorem tilt_zero (P : Bulk l) (i : Fin n → C) : S.tiltBase P 0 i = S.base P i := by
  simp [tiltBase,base,obliquePoint]

variable [Nonempty C] (D : Calibrated C P)

include D in
theorem tilt_log (hn : 0 < n) (hw : exp (π*|w|) ≤ 2) (i : Fin n → C)
    (hi : 0 < S.tiltBase P w i) :
    log (S.tiltBase P w i) ≤ 2*penalty C/n - (1-S.base P i)/2 ∧
    log (S.tiltBase P w i) ≤ 2*penalty C/n := by
  let a := S.tiltBase P w i
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have he : exp (-(-(n:ℝ)*log a)/n) ≤ ‖(S.line i).bare P (obliquePoint w)‖^2 := by
    rw [neg_mul,neg_neg,mul_div_cancel_left₀ _ hn'.ne',exp_log hi]
    exact le_rfl
  have ht := D.oblique_loss (S.line i) hn (oblique_re w) (by rw [oblique_im]) he
  have hc := (S.line i).centreLoss_nonneg P hn D.count D.ang D.acute
  have hp := nonneg_of_mul_nonneg_right ((mul_nonneg hn'.le hc).trans ht) (exp_pos _)
  have hh : (n:ℝ)*(S.line i).centreLoss P ≤
      2*(-(n:ℝ)*log a + penalty C*2) :=
    ht.trans (mul_le_mul hw (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hw (penalty_nonneg C))) hp zero_le_two)
  have hb : 1-S.base P i ≤ (S.line i).centreLoss P := by
    rw [base,RowLine.centreLoss]
    exact sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _)
      ((S.line i).reduced_le_bare P centre_band) _) _
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ hn']
    change (log a + _) * _ ≤ _
    linarith only [hh,mul_le_mul_of_nonneg_left hb hn'.le]
  rw [le_div_iff₀ hn']
  change log a * _ ≤ _
  linarith only [hh,mul_nonneg hn'.le hc]

private theorem log_lower {b : ℝ} (hb : 1/2 ≤ b) (hb' : b ≤ 1) :
    2*(b-1) ≤ log b := by
  have hp : 0 < b := by linarith
  have he := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at he
  have hl := mul_le_mul_of_nonneg_left he hp.le
  rw [mul_sub,mul_inv_cancel₀ hp.ne'] at hl
  apply le_of_mul_le_mul_left _ hp
  nlinarith

include D in
theorem tilt_square (hn : 0 < n) (hw : exp (π*|w|) ≤ 2) (hk : (k:ℝ) ≤ B*n)
    (hm : 4*m ≤ k) (i : Fin n → C) :
    S.tiltBase P w i ^ k ≤ exp (2*penalty C*B) * (S.base P i^m + exp (-(k:ℝ)/4)) := by
  have hp := S.base_nonneg P i
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hh : (k:ℝ)*(2*penalty C/n) ≤ 2*penalty C*B := by
    rw [← mul_div_assoc,div_le_iff₀ hn',mul_comm (k:ℝ),mul_assoc (2*penalty C) B]
    exact mul_le_mul_of_nonneg_left hk (mul_nonneg zero_le_two (penalty_nonneg C))
  by_cases hk' : k = 0
  · subst k
    have he : 0 ≤ 2*penalty C*B := by simpa using hh
    rw [pow_zero,Nat.cast_zero,neg_zero,zero_div,exp_zero]
    exact one_le_mul_of_one_le_of_one_le (one_le_exp_iff.mpr he)
      (le_add_of_nonneg_left (pow_nonneg hp _))
  rcases (S.tilt_nonneg P w i).eq_or_lt with hi|hi
  · rw [← hi,zero_pow hk']
    positivity
  obtain ⟨h₁,h₂⟩ := S.tilt_log D hn hw i hi
  rw [← exp_log hi,← exp_nat_mul]
  rcases le_total (S.base P i) (1/2) with hb|hb
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (pow_nonneg hp m)) (exp_pos _).le)
    rw [← exp_add,exp_le_exp]
    linarith only [hh,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) k)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (exp_pos _).le) (exp_pos _).le)
  rcases le_total 1 (S.base P i) with h₃|h₃
  · exact (exp_le_exp.mpr ((mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)).trans hh)).trans
      (le_mul_of_one_le_right (exp_pos _).le (one_le_pow₀ h₃))
  have h₄ := log_lower hb h₃
  have h₅ : 4*(m:ℝ) ≤ k := by exact_mod_cast hm
  rw [← exp_log (by linarith : 0 < S.base P i),← exp_nat_mul,← exp_add,exp_le_exp]
  linarith only [hh,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) k),
    mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg (α := ℝ) m),
    mul_nonneg (sub_nonneg.mpr h₅) (sub_nonneg.mpr h₃)]

end Quench.Potts.RowSpectrum
