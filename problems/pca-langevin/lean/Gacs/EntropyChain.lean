import Gacs.MarginalEntropy

/-!
# The chain rule on finite weights

A statistic accounts for precisely the divergence of its pushforward.
The residual is the divergence to the lift with its marginal fixed.
We also record the formula for a conditionally independent coordinate.
-/

noncomputable section

namespace Gacs.Erasure

open Finset Real

variable {X Y Z A : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] [Fintype A] [DecidableEq A]

theorem integral_push (p : X → ℝ) (f : X → Y) (g : Y → ℝ) :
    ∑ y, push f p y * g y = ∑ x, p x * g (f x) := by
  rw [← sum_fiberwise (univ : Finset X) f]
  refine sum_congr rfl ?_
  intro y _
  rw [push,sum_mul]
  refine sum_congr rfl ?_
  intro x hx
  rw [(mem_filter.mp hx).2]

omit [Fintype Y] in
theorem push_pos {p : X → ℝ} (h : ∀ x, 0 ≤ p x) (f : X → Y)
    {x : X} (hx : p x ≠ 0) : 0 < push f p (f x) := by
  exact lt_of_lt_of_le (lt_of_le_of_ne (h x) (Ne.symm hx))
    (single_le_sum (f := p) (fun x _ => h x) (mem_filter.mpr ⟨mem_univ x,rfl⟩))

omit [Fintype Y] in
theorem Valid.toLift {p q : X → ℝ} (h : Valid p q) (f : X → Y) :
    Valid p (lift f p q) := by
  refine ⟨h.left,(h.lifted f).left,?_⟩
  intro x he
  by_contra hx
  have hq : q x ≠ 0 := mt (h.ac x) hx
  exact (mul_ne_zero hq (div_ne_zero (push_pos h.left f hx).ne'
    (push_pos h.right f hq).ne')) he

theorem chain {p q : X → ℝ} (h : Valid p q) (f : X → Y) :
    kl p q = kl p (lift f p q) + kl (push f p) (push f q) := by
  rw [kl,kl,kl]
  simp only [entry]
  rw [integral_push p f (fun y => log (push f p y / push f q y)),← sum_add_distrib]
  refine sum_congr rfl ?_
  intro x _
  by_cases hx : p x = 0
  · simp [hx]
  have hq : q x ≠ 0 := mt (h.ac x) hx
  have hy := div_ne_zero (push_pos h.left f hx).ne' (push_pos h.right f hq).ne'
  rw [← mul_add, lift,log_div hx (mul_ne_zero hq hy),log_mul hq hy,log_div hx hq]
  ring

def pairLaw (p : Y → ℝ) (r : A → ℝ) (z : Y × A) := p z.1 * r z.2

omit [DecidableEq A] in
theorem pair_push (p : Y → ℝ) (r : A → ℝ) (hr : ∑ a, r a = 1) :
    push Prod.fst (pairLaw p r) = p := by
  ext y
  rw [push,sum_filter,Fintype.sum_prod_type]
  rw [sum_comm]
  simp [pairLaw,← mul_sum,hr]

omit [DecidableEq Y] [Fintype Z] in
theorem pair_map (p : Y → ℝ) (r : A → ℝ) (g : Y → Z) :
    push (fun y : Y × A => (g y.1, y.2)) (pairLaw p r) = pairLaw (push g p) r := by
  ext ⟨z,a⟩
  rw [push,sum_filter,Fintype.sum_prod_type,pairLaw,push,sum_filter,sum_mul]
  refine sum_congr rfl ?_
  intro y _
  by_cases e : g y = z <;> simp [e,pairLaw]

omit [DecidableEq A] in
theorem pair_lift {p : Y × A → ℝ} {q : Y → ℝ} {r : A → ℝ}
    (hr : ∑ a, r a = 1) (h : Valid p (pairLaw q r)) :
    lift Prod.fst p (pairLaw q r) = pairLaw (push Prod.fst p) r := by
  funext z
  rw [lift,pair_push q r hr,pairLaw,pairLaw]
  by_cases hz : q z.1 = 0
  · have hp := (h.pushforward Prod.fst).ac z.1 (by rw [pair_push q r hr,hz])
    simp [hz,hp]
  · field_simp

omit [DecidableEq A] in
theorem pair_chain {p : Y × A → ℝ} {q : Y → ℝ} {r : A → ℝ}
    (hr : ∑ a, r a = 1) (h : Valid p (pairLaw q r)) :
    kl p (pairLaw q r) = kl p (pairLaw (push Prod.fst p) r) + kl (push Prod.fst p) q := by
  have hc := chain h Prod.fst
  have he := pair_lift hr h
  rw [he,pair_push q r hr] at hc
  exact hc

theorem loss_mono {p : Y × A → ℝ} {q : Y → ℝ} {r : A → ℝ}
    (hr : ∑ a, r a = 1) (h : Valid p (pairLaw q r)) (g : Y → Z) :
    let f := fun y : Y × A => (g y.1, y.2)
    kl (push f p) (push f (pairLaw q r)) -
      kl (push g (push Prod.fst p)) (push g q) ≤
      kl p (pairLaw q r) - kl (push Prod.fst p) q := by
  intro f
  have hf := h.pushforward f
  have e : push f (pairLaw q r) = pairLaw (push g q) r := pair_map q r g
  rw [e] at hf ⊢
  have ep : push Prod.fst (push f p) = push g (push Prod.fst p) := by
    rw [← push_comp,← push_comp]
    rfl
  rw [pair_chain hr h,pair_chain hr hf,ep,add_sub_cancel_right,add_sub_cancel_right]
  have hv := h.toLift Prod.fst
  rw [pair_lift hr h] at hv
  have hb := process hv f
  rw [show push f (pairLaw (push Prod.fst p) r) =
    pairLaw (push g (push Prod.fst p)) r from pair_map _ _ _] at hb
  exact hb

end Gacs.Erasure
