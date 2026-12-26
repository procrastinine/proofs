import Kpz.Graded.FreshGram

/-!
# Hilbert–Schmidt bound on the register left by a single site

For two even colours the order-s terms of the coefficient cancel.
When at least one colour is odd, the occupation estimate saves a
factor of s in the square of the norm.
-/

noncomputable section

open Matrix Finset Kpz.Rows Kpz.CurrentBound Kpz.LaxFamily

namespace Kpz.Graded

variable {d : ℕ} (odd : Fin d → Prop) [DecidablePred odd] (s : ℕ)

lemma norm_sg (b c : Fin d) : ‖sg odd b c‖ = 1 := by
  unfold sg; split <;> simp

lemma norm_offset (hs : 1 ≤ s) : ‖offset s s‖ ≤ 2 * s := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  unfold offset
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg
    (Nat.cast_nonneg _), Complex.norm_ofNat]
  have h := norm_sub_le (s : ℂ) 1
  rw [Complex.norm_natCast, norm_one] at h
  linarith

lemma hn_mul_total_le (X : Matrix (Sec odd s) (Sec odd s) ℂ) :
    hn (X * total odd s (oddP odd)) ≤ d * hn X := by
  apply hn_le_of_sq_le (Nat.cast_nonneg _)
  rw [hn_hs, hn_hs, total_oddP, hs, hs, Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [mul_diagonal, norm_mul, Complex.norm_natCast, mul_pow, mul_comm]
  have hj : j.1.2.card ≤ d := (card_le_univ _).trans_eq (Fintype.card_fin d)
  gcongr

def freshConst (d : ℕ) : ℝ := 20 * (d + 1 : ℝ)

lemma hn_residual_le {z e : ℂ} (hs : 1 ≤ s) (b c : Fin d)
    (hz : ‖z‖ ≤ 4 * s) (he : ‖e‖ = 1)
    (hc : ¬odd b → ¬odd c → z + e * ((s + d : ℂ) - sg odd c c) = d) :
    hn (residual odd s z e b c) ≤
      freshConst d * Real.sqrt (Fintype.card (Sec odd s)) * s * Real.sqrt s := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  let A := z + e * ((s + d : ℂ) - sg odd c c)
  let E := (reg odd s).e b c
  have h1 : hn (residual odd s z e b c) ≤ (‖A‖ + 2 * d) * hn E := by
    rw [residual, sub_eq_add_neg]
    refine (hn_add_le _ _).trans ?_
    rw [hn_neg, hn_smul, hn_smul, norm_mul, he, one_mul, Complex.norm_ofNat, add_mul, mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hn_mul_total_le odd s E) (by norm_num))
  refine h1.trans ?_
  apply le_of_sq_le_sq _ (by unfold freshConst; positivity)
  rw [mul_pow, hn_hs, mul_pow (_ * _ * _), mul_pow (_ * Real.sqrt _), mul_pow (freshConst d),
    Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (reg_hs_le odd s b c hs) (sq_nonneg _)).trans ?_
  split_ifs with h
  · have ha : ‖A‖ + 2 * d ≤ 10 * (d + 1 : ℝ) * s := by
      have hh := norm_add_le z (e * ((s + d : ℂ) - sg odd c c))
      rw [norm_mul, he, one_mul] at hh
      have h2 := norm_sub_le (s + d : ℂ) (sg odd c c)
      rw [norm_sg] at h2
      have h3 := norm_add_le (s : ℂ) (d : ℂ)
      rw [Complex.norm_natCast, Complex.norm_natCast] at h3
      dsimp [A]
      nlinarith [mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg (α := ℝ) d)]
    calc _ ≤ (10 * (d + 1 : ℝ) * s)^2 * (Fintype.card (Sec odd s) * (2 * s : ℝ)) := by gcongr
      _ ≤ _ := by unfold freshConst; ring_nf; gcongr <;> norm_num
  · have h' := not_or.mp h
    rw [show A = d from hc h'.1 h'.2, Complex.norm_natCast]
    have ha : (d : ℝ) + 2 * d ≤ 10 * (d + 1 : ℝ) := by linarith
    calc _ ≤ (10 * (d + 1 : ℝ))^2 * (Fintype.card (Sec odd s) * (2 * (s : ℝ)^2)) * (s : ℝ) := by
                refine (le_mul_of_one_le_right (by positivity) hs').trans' ?_
                gcongr
      _ ≤ _ := by unfold freshConst; ring_nf; gcongr <;> norm_num

end Kpz.Graded
