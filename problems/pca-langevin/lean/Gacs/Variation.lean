import Gacs.RelativeEntropy

/-!
# From relative entropy to variation distance

The intermediate estimate uses the square-root distance of probability
weights. An atom lower bound gives an entropy bound for arbitrary starts.
-/

noncomputable section
namespace Gacs.Erasure
open Finset Real

theorem root_entry {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (ac : q = 0 → p = 0) :
    (√p - √q)^2 ≤ entry p q - p + q := by
  rcases hp.eq_or_lt with he|hp
  · simp [← he,entry,sq_sqrt hq]
  have hq' : 0 < q := lt_of_le_of_ne hq fun e => hp.ne' (ac e.symm)
  have hsp := Real.sqrt_pos.mpr hp
  have hsq := Real.sqrt_pos.mpr hq'
  have hl := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (div_pos hsq hsp)) hp.le
  have he : p * (√q / √p) = √p*√q := by
    rw [← mul_div_assoc,div_eq_iff hsp.ne']
    nlinarith [congrArg (fun x : ℝ => x * √q) (sq_sqrt hp.le)]
  rw [mul_sub,he,log_div hsq.ne' hsp.ne',log_sqrt hq,log_sqrt hp.le] at hl
  rw [entry,log_div hp.ne' hq'.ne']
  nlinarith [sq_sqrt hp.le,sq_sqrt hq]

variable {X : Type*} [Fintype X]

def variation (p q : X → ℝ) := (∑ x, |p x - q x|) / 2

theorem variation_sq {p q : X → ℝ} (h : Valid p q) (hp : ∑ x, p x = 1)
    (hq : ∑ x, q x = 1) : variation p q ^ 2 ≤ kl p q := by
  have h1 : ∑ x, |√(p x) - √(q x)|^2 ≤ kl p q := by
    simp only [sq_abs]
    have hh := sum_le_sum (s := univ) fun x _ =>
      root_entry (h.left x) (h.right x) (h.ac x)
    rw [sum_add_distrib,sum_sub_distrib,hp,hq,sub_add_cancel] at hh
    exact hh
  have h2 : ∑ x, (√(p x) + √(q x))^2 ≤ 4 := by
    have hh : ∀ x, (√(p x) + √(q x))^2 ≤ 2*p x + 2*q x := by
      intro x
      nlinarith [sq_nonneg (√(p x)-√(q x)),sq_sqrt (h.left x),sq_sqrt (h.right x)]
    refine (sum_le_sum (s := univ) fun x _ => hh x).trans ?_
    rw [sum_add_distrib,← mul_sum,← mul_sum,hp,hq]
    norm_num
  have hm (x : X) : |√(p x)-√(q x)| * (√(p x)+√(q x)) = |p x-q x| := by
    have e : (√(p x)-√(q x)) * (√(p x)+√(q x)) = p x-q x := by
      nlinarith [sq_sqrt (h.left x),sq_sqrt (h.right x)]
    rw [← e,abs_mul,abs_of_nonneg (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _))]
  have hc := sum_mul_sq_le_sq_mul_sq (univ : Finset X)
    (fun x => |√(p x)-√(q x)|) (fun x => √(p x)+√(q x))
  have ht := hc.trans (mul_le_mul h1 h2
    (sum_nonneg fun _ _ => sq_nonneg _) (nonneg h hp hq))
  simp only [hm] at ht
  unfold variation
  linarith

theorem atom_bound {p q : X → ℝ} (hp : ∑ x, p x = 1) (h : ∀ x, 0 ≤ p x)
    {δ : ℝ} (hd : 0 < δ) (hq : ∀ x, δ ≤ q x) : kl p q ≤ -log δ := by
  have he (x : X) : entry (p x) (q x) ≤ p x * (-log δ) := by
    rcases (h x).eq_or_lt with e|hx
    · simp [entry,← e]
    have hf : p x ≤ 1 := (single_le_sum (f := p) (fun y _ => h y) (mem_univ x)).trans_eq hp
    rw [entry,log_div hx.ne' (hd.trans_le (hq x)).ne']
    exact mul_le_mul_of_nonneg_left
      (by linarith [log_le_log hd (hq x),log_nonpos hx.le hf]) hx.le
  refine (sum_le_sum (s := univ) fun x _ => he x).trans_eq ?_
  rw [← sum_mul,hp,one_mul]

end Gacs.Erasure
