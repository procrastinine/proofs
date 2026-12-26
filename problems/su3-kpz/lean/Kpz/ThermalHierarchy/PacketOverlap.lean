import Mathlib

/-!
# Quadratic forms of slowly varying packets on a ring

Let `g x y` be a kernel on a ring that depends only on `y - x`. If it is small
unless `x` and `y` are close, then its quadratic form in a slowly varying
packet `φ` is close to the sum of the kernel over `y` times the squared norm
of `φ`. The error at short distances contains the squared norm of the
discrete derivative of `φ`.
-/

noncomputable section

open Finset

namespace Kpz.ThermalHierarchy.Packet

variable {n : ℕ} [NeZero n]

/-- The squared change of a function under a translation of the ring. -/
def gap (φ : Fin n → ℝ) (r : Fin n) : ℝ := ∑ x, (φ (x+r) - φ x)^2

omit [NeZero n] in
lemma gap_nonneg (φ : Fin n → ℝ) (r : Fin n) : 0 ≤ gap φ r := sum_nonneg fun _ _ => sq_nonneg _

lemma sum_shift (f : Fin n → ℝ) (r : Fin n) : ∑ x, f (x+r) = ∑ x, f x :=
  Equiv.sum_comp (Equiv.addRight r) f

lemma gap_nsmul (φ : Fin n → ℝ) (k : ℕ) : gap φ (k • (1 : Fin n)) ≤ (k:ℝ)^2*gap φ 1 := by
  have h₁ (x : Fin n) : φ (x + k • (1 : Fin n)) - φ x =
      ∑ i ∈ range k, (φ (x + i • (1 : Fin n) + 1) - φ (x + i • (1 : Fin n))) := by
    have := Finset.sum_range_sub (fun i : ℕ => φ (x + i • (1 : Fin n))) k
    rw [zero_nsmul,add_zero] at this
    rw [← this]
    refine sum_congr rfl fun i _ => ?_
    rw [succ_nsmul,add_assoc]
  calc gap φ (k • (1 : Fin n)) ≤ ∑ x : Fin n, (k:ℝ)*∑ i ∈ range k,
        (φ (x + i • (1 : Fin n) + 1) - φ (x + i • (1 : Fin n)))^2 := by
        refine sum_le_sum fun x _ => ?_
        rw [h₁]
        have := sq_sum_le_card_mul_sum_sq (s := range k)
          (f := fun i => φ (x + i • (1 : Fin n) + 1) - φ (x + i • (1 : Fin n)))
        rwa [card_range] at this
    _ = _ := by
      rw [← mul_sum,sum_comm]
      have h₂ (i : ℕ) : ∑ x : Fin n, (φ (x + i • (1 : Fin n) + 1) - φ (x + i • (1 : Fin n)))^2 =
          gap φ 1 := sum_shift (fun x => (φ (x+1) - φ x)^2) (i • (1 : Fin n))
      rw [sum_congr rfl fun i _ => h₂ i,sum_const,card_range,nsmul_eq_mul]
      ring

lemma gap_neg (φ : Fin n → ℝ) (r : Fin n) : gap φ (-r) = gap φ r := by
  unfold gap
  rw [← sum_shift (fun x => (φ (x + -r) - φ x)^2) r]
  refine sum_congr rfl fun x _ => ?_
  rw [add_neg_cancel_right]; ring

lemma val_nsmul (k : ℕ) : (k • (1 : Fin n)).val = k % n := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul,Fin.val_add,ih,Fin.val_one',← Nat.add_mod]

lemma nsmul_val (r : Fin n) : r.val • (1 : Fin n) = r :=
  Fin.ext (by rw [val_nsmul,Nat.mod_eq_of_lt r.isLt])

/-- The autocorrelation differs from the squared norm by half the squared change. -/
lemma overlap_shift (φ : Fin n → ℝ) (r : Fin n) :
    ∑ x, φ x*φ (x+r) = ∑ x, φ x^2 - gap φ r/2 := by
  have h : gap φ r = 2*∑ x, φ x^2 - 2*∑ x, φ x*φ (x+r) := by
    have h₁ : gap φ r = ∑ x, φ (x+r)^2 + ∑ x, φ x^2 - 2*∑ x, φ x*φ (x+r) := by
      rw [mul_sum,← sum_add_distrib,← sum_sub_distrib]
      exact sum_congr rfl fun x _ => by ring
    rw [h₁,sum_shift (fun x => φ x^2)]; ring
  rw [h]; ring

lemma gap_le (φ : Fin n → ℝ) (r : Fin n) : gap φ r ≤ 4*∑ x, φ x^2 := by
  calc gap φ r ≤ ∑ x, (2*φ (x+r)^2 + 2*φ x^2) :=
        sum_le_sum fun x _ => by nlinarith [sq_nonneg (φ (x+r) + φ x)]
    _ = _ := by
      rw [sum_add_distrib,← mul_sum,← mul_sum,sum_shift (fun x => φ x^2)]; ring

/-- **The quadratic form of a short-range kernel.** -/
theorem packet_overlap (g : Fin n → Fin n → ℂ) (ht : ∀ x y z, g (x+z) (y+z) = g x y)
    (φ : Fin n → ℝ) {A B : ℝ} {R : ℕ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hnear : ∀ x y, ‖g x y‖ ≤ A)
    (hfar : ∀ r : Fin n, R ≤ r.val → r.val + R ≤ n → ‖g 0 r‖ ≤ B) :
    ‖(∑ x, ∑ y, ((φ x*φ y:ℝ):ℂ)*g x y) - (∑ x, ∑ y, g x y)/n*((∑ x, φ x^2 : ℝ):ℂ)‖ ≤
      A*(R:ℝ)^3*gap φ 1 + 2*n*B*∑ x, φ x^2 := by
  have hn : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have h₀ (x r : Fin n) : g x (x+r) = g 0 r := by
    have := ht 0 r x
    rwa [zero_add,add_comm r x] at this
  have hs (f : Fin n → Fin n → ℂ) : ∑ x, ∑ y, f x y = ∑ r, ∑ x, f x (x+r) := by
    rw [sum_comm (s := univ (α := Fin n)) (t := univ) (f := fun r x => f x (x+r))]
    refine sum_congr rfl fun x _ => ?_
    exact (Equiv.sum_comp (Equiv.addLeft x) (f x)).symm
  have h₁ : (∑ x, ∑ y, g x y)/n = ∑ r, g 0 r := by
    rw [hs,div_eq_iff hn,sum_mul]
    refine sum_congr rfl fun r _ => ?_
    simp only [h₀,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  have h₂ : ∑ x, ∑ y, ((φ x*φ y:ℝ):ℂ)*g x y = ∑ r, ((∑ x, φ x^2 - gap φ r/2 : ℝ):ℂ)*g 0 r := by
    rw [hs]
    refine sum_congr rfl fun r _ => ?_
    simp only [h₀]
    rw [← sum_mul,← Complex.ofReal_sum,overlap_shift]
  have h₃ : (∑ x, ∑ y, ((φ x*φ y:ℝ):ℂ)*g x y) - (∑ x, ∑ y, g x y)/n*((∑ x, φ x^2 : ℝ):ℂ) =
      ∑ r, -(((gap φ r/2 : ℝ):ℂ)*g 0 r) := by
    rw [h₁,h₂,sum_mul,← sum_sub_distrib]
    refine sum_congr rfl fun r _ => ?_
    push_cast; ring
  have hS : 0 ≤ ∑ x, φ x^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hG := gap_nonneg φ 1
  have h₄ (r : Fin n) : ‖-(((gap φ r/2 : ℝ):ℂ)*g 0 r)‖ ≤
      (if r.val < R then A*(R:ℝ)^2*gap φ 1/2 else 0) +
      (if n < r.val + R then A*(R:ℝ)^2*gap φ 1/2 else 0) + 2*B*∑ x, φ x^2 := by
    have h₅ := gap_nonneg φ r
    rw [norm_neg,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    have hp : 0 ≤ A*(R:ℝ)^2*gap φ 1/2 := by positivity
    have hq : 0 ≤ 2*B*∑ x, φ x^2 := by positivity
    have hclose (k : ℕ) (hk : k ≤ R) (he : gap φ r = gap φ (k • (1 : Fin n))) :
        gap φ r/2*‖g 0 r‖ ≤ A*(R:ℝ)^2*gap φ 1/2 := by
      have h₆ : gap φ r ≤ (R:ℝ)^2*gap φ 1 := by
        rw [he]
        refine (gap_nsmul φ k).trans (mul_le_mul_of_nonneg_right ?_ hG)
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hk) 2
      calc _ ≤ (R:ℝ)^2*gap φ 1/2*A := mul_le_mul (by linarith) (hnear 0 r) (norm_nonneg _)
            (by positivity)
        _ = _ := by ring
    by_cases h₆ : r.val < R
    · have := hclose r.val h₆.le (by rw [nsmul_val])
      rw [if_pos h₆]
      split_ifs <;> linarith
    by_cases h₇ : n < r.val + R
    · have h₈ : gap φ r = gap φ ((n - r.val) • (1 : Fin n)) := by
        rw [← gap_neg]
        congr 1
        rw [neg_eq_iff_add_eq_zero]
        nth_rewrite 1 [← nsmul_val r]
        rw [← add_nsmul,show r.val + (n-r.val) = n by omega]
        apply Fin.ext
        rw [val_nsmul,Nat.mod_self]; rfl
      have := hclose (n-r.val) (by omega) h₈
      rw [if_pos h₇]
      split_ifs <;> linarith
    · rw [if_neg h₆,if_neg h₇,add_zero,zero_add]
      have h₈ := hfar r (by omega) (by omega)
      calc _ ≤ 4*(∑ x, φ x^2)/2*B := mul_le_mul (by linarith [gap_le φ r]) h₈ (norm_nonneg _)
            (by positivity)
        _ = _ := by ring
  rw [h₃]
  refine (norm_sum_le_of_le _ fun r _ => h₄ r).trans ?_
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← sum_filter,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have h₅ : ((univ.filter fun r : Fin n => r.val < R).card : ℝ) ≤ R := by
    refine Nat.cast_le.mpr ?_
    calc _ ≤ (range R).card := card_le_card_of_injOn (fun r : Fin n => r.val)
          (fun r hr => by simpa using hr) (fun a _ b _ h => Fin.ext h)
      _ = R := card_range R
  have h₆ : ((univ.filter fun r : Fin n => n < r.val + R).card : ℝ) ≤ R := by
    refine Nat.cast_le.mpr ?_
    calc _ ≤ (range R).card := card_le_card_of_injOn (fun r : Fin n => n - r.val)
          (fun r hr => by
            simp only [coe_filter,mem_univ,true_and,Set.mem_setOf_eq] at hr
            simp only [coe_range,Set.mem_Iio]; omega)
          (fun a _ b _ h => Fin.ext (by have := a.isLt; have := b.isLt; simp only at h; omega))
      _ = R := card_range R
  have hp : 0 ≤ A*(R:ℝ)^2*gap φ 1/2 := by positivity
  calc _ ≤ R*(A*(R:ℝ)^2*gap φ 1/2) + R*(A*(R:ℝ)^2*gap φ 1/2) + n*(2*B*∑ x, φ x^2) := by gcongr
    _ = _ := by ring

end Kpz.ThermalHierarchy.Packet
