import Gacs.CA

/-!
# Two scalar Jensen inequalities for the information bound

Let `w e z` be the mass of a spectral component `e` at outcome `z` of
a product measurement. The comparison weights `d z` will be the inverse
square roots of products of marginal probabilities.
-/

noncomputable section
namespace Gacs.Correlation
open Finset Real

variable {E Z : Type*} [Fintype E] [Fintype Z]

private theorem positive_term {f : Z → ℝ} (h : 0 < ∑ z, f z) :
    ∃ z ∈ (univ : Finset Z), 0 < f z := by
  by_contra! hn
  exact h.not_ge (sum_nonpos hn)

theorem log_mean {p d : Z → ℝ} {m r : ℝ}
    (hp : ∀ z, 0 ≤ p z) (hd : ∀ z, 0 < d z) (hr : 0 < r)
    (hm : ∑ z, p z = m) (he : ∑ z, p z * d z = m*r) :
    ∑ z, p z * log (d z) ≤ m*log r := by
  have hb (z : Z) : p z * log (d z) ≤ p z * d z / r - p z + p z * log r := by
    have hh := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos (hd z) hr)) (hp z)
    rw [log_div (hd z).ne' hr.ne',mul_sub,mul_sub,mul_one,← mul_div_assoc] at hh
    linarith
  refine (sum_le_sum (s := univ) fun z _ => hb z).trans_eq ?_
  rw [sum_add_distrib,sum_sub_distrib,← sum_div,← sum_mul,he,hm,mul_div_cancel_right₀ _ hr.ne',
    sub_self,zero_add]

def overlap (w : E → Z → ℝ) (d : Z → ℝ) (e : E) := ∑ z, w e z * d z

omit [Fintype E] in
theorem overlap_pos {w : E → Z → ℝ} {d : Z → ℝ} {p : E → ℝ}
    (hw : ∀ e z, 0 ≤ w e z) (hd : ∀ z, 0 < d z)
    (hp : ∀ e, 0 < p e) (he : ∀ e, ∑ z, w e z = p e) (e : E) :
    0 < overlap w d e := by
  have ht : 0 < ∑ z, w e z := (hp e).trans_eq (he e).symm
  obtain ⟨z,hz,h⟩ := positive_term ht
  exact lt_of_lt_of_le (mul_pos h (hd z))
    (single_le_sum (f := fun i => w e i * d i)
      (fun i _ => mul_nonneg (hw e i) (hd i).le) hz)

theorem overlap_log {w : E → Z → ℝ} {d : Z → ℝ} {p : E → ℝ}
    (hw : ∀ e z, 0 ≤ w e z) (hd : ∀ z, 0 < d z)
    (hp : ∀ e, 0 < p e) (he : ∀ e, ∑ z, w e z = p e) (hn : ∑ e, p e = 1) :
    (∑ e, p e * log (p e)) + 2 * (∑ e, ∑ z, w e z * log (d z)) ≤
      log (∑ e, overlap w d e ^ 2) := by
  let s := overlap w d
  have hs : ∀ e, 0 < s e := overlap_pos hw hd hp he
  have hc (e : E) :
      p e * log (p e) + 2 * (∑ z, w e z * log (d z)) ≤ p e * log (s e ^ 2 / p e) := by
    have hb := log_mean (hw e) hd (div_pos (hs e) (hp e)) (he e)
      (show ∑ z, w e z * d z = p e * (s e / p e) by rw [mul_div_cancel₀ _ (hp e).ne']; rfl)
    rw [log_div (hs e).ne' (hp e).ne'] at hb
    rw [log_div (pow_ne_zero _ (hs e).ne') (hp e).ne',log_pow]
    norm_num
    linarith
  have hq : 0 < ∑ e, s e^2 := by
    obtain ⟨e,he',_⟩ := positive_term (show 0 < ∑ e, p e by rw [hn]; exact one_pos)
    exact lt_of_lt_of_le (pow_pos (hs e) 2) (single_le_sum (f := fun i => s i^2)
      (fun _ _ => sq_nonneg _) he')
  rw [mul_sum,← sum_add_distrib]
  refine (sum_le_sum (s := univ) fun e _ => hc e).trans ?_
  have hsum : ∑ e, p e * (s e^2 / p e) = 1 * ∑ e, s e^2 := by
    rw [one_mul]
    exact sum_congr rfl fun e _ => mul_div_cancel₀ _ (hp e).ne'
  simpa only [one_mul] using log_mean (fun e => (hp e).le)
    (fun e => div_pos (pow_pos (hs e) 2) (hp e)) hq hn hsum

end Gacs.Correlation
