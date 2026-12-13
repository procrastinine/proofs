import Kpz.Profile.ScatterStripResolvent

/-!
# Relative variation of a product of affine factors

We need only the degree and a lower bound for the distance of
the poles from a real interval. These estimates apply without
change to a product of several matrix numerators.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped ComplexConjugate

namespace Kpz.Profile.Scatter

structure Denominator (I : Set ℝ) (ε : ℝ) (n : ℕ) (f : ℝ → ℂ) : Prop where
  pos : 0 < ε
  ne : ∀ x ∈ I, f x ≠ 0
  growth : ∀ x ∈ I, ∀ y ∈ I,
    ‖f y - f x‖ ≤ ((1 + |y-x| / ε)^n - 1) * ‖f x‖
  poly : PolyBound n f

namespace Denominator

variable {I : Set ℝ} {ε : ℝ} {m n : ℕ} {f g : ℝ → ℂ}

lemma one (he : 0 < ε) : Denominator I ε 0 (fun _ => 1) :=
  ⟨he,fun _ _ => one_ne_zero,by simp, PolyBound.const _⟩

lemma mono (h : Denominator I ε m f) (hm : m ≤ n) : Denominator I ε n f := by
  refine ⟨h.pos,h.ne, fun x hx y hy => (h.growth x hx y hy).trans ?_, h.poly.mono hm⟩
  have he := h.pos
  exact mul_le_mul_of_nonneg_right
    (sub_le_sub (pow_le_pow_right₀ (by exact le_add_of_nonneg_right (by positivity)) hm) le_rfl)
    (norm_nonneg _)

lemma norm_le (h : Denominator I ε m f) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    ‖f y‖ ≤ (1 + |y-x| / ε)^m * ‖f x‖ := by
  linarith [h.growth x hx y hy, norm_sub_norm_le (f y) (f x)]

lemma mul (h : Denominator I ε m f) (k : Denominator I ε n g) :
    Denominator I ε (m+n) (fun x => f x * g x) := by
  refine ⟨h.pos,fun x hx => mul_ne_zero (h.ne x hx) (k.ne x hx), ?_, h.poly.mul k.poly⟩
  intro x hx y hy
  let r := 1 + |y-x| / ε
  have hε := h.pos
  have hr : 1 ≤ r := le_add_of_nonneg_right (by positivity)
  calc
    ‖f y*g y - f x*g x‖ = ‖(f y-f x)*g y + f x*(g y-g x)‖ := by congr 1; ring
    _ ≤ ‖(f y-f x)*g y‖ + ‖f x*(g y-g x)‖ := norm_add_le _ _
    _ ≤ ((r^m-1)*‖f x‖) * (r^n * ‖g x‖) + ‖f x‖ * ((r^n-1)*‖g x‖) := by
      rw [norm_mul,norm_mul]
      exact add_le_add (mul_le_mul (h.growth x hx y hy) (k.norm_le hx hy) (norm_nonneg _)
        (mul_nonneg (sub_nonneg.mpr (one_le_pow₀ hr)) (norm_nonneg _)))
        (mul_le_mul_of_nonneg_left (k.growth x hx y hy) (norm_nonneg _))
    _ = (r^(m+n)-1)*‖f x*g x‖ := by rw [norm_mul,pow_add]; ring

lemma pow (h : Denominator I ε n f) (k : ℕ) : Denominator I ε (k*n) (fun x => f x ^ k) := by
  induction k with
  | zero => simp only [pow_zero, zero_mul]; exact one h.pos
  | succ k ih => simp only [pow_succ,Nat.succ_mul]; exact ih.mul h

lemma conjugate (h : Denominator I ε n f) : Denominator I ε n (fun x => conj (f x)) := by
  refine ⟨h.pos,fun x hx => by simpa using h.ne x hx, ?_, h.poly.conjugate⟩
  intro x hx y hy
  simpa only [← map_sub, Complex.norm_conj] using h.growth x hx y hy

lemma simple (he : 0 < ε) (hp : PolyBound 1 f) (hf : ∀ x ∈ I, ε ≤ ‖f x‖)
    (hl : ∀ x ∈ I, ∀ y ∈ I, ‖f y-f x‖ ≤ |y-x|) :
    Denominator I ε 1 f := by
  refine ⟨he,fun x hx => norm_pos_iff.mp (he.trans_le (hf x hx)), ?_, hp⟩
  intro x hx y hy
  rw [pow_one,add_sub_cancel_left]
  exact (hl x hx y hy).trans
    ((div_mul_cancel₀ _ he.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left (hf x hx) (by positivity)))

lemma poles (S : Finset ℝ) (he : 0 < ε) (hp : PolyBound 1 f)
    (hf : ∀ r ∈ S, ∀ x ∈ I, ε ≤ ‖(r:ℂ) + f x‖)
    (hl : ∀ x ∈ I, ∀ y ∈ I, ‖f y-f x‖ ≤ |y-x|) :
    Denominator I ε S.card (fun t => poleProduct S (f t)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [poleProduct,prod_empty,card_empty]; exact one he
  | @insert r S hr ih =>
    have hu := simple (f := fun t => (r:ℂ)+f t) he ((PolyBound.const _).add hp)
      (hf r (mem_insert_self _ _))
      (fun x hx y hy => by simpa only [add_sub_add_left_eq_sub] using hl x hx y hy)
    simp only [poleProduct,prod_insert hr, card_insert_of_notMem hr, Nat.add_comm S.card 1]
    exact hu.mul (ih (fun a ha => hf a (mem_insert_of_mem ha)))

end Denominator
end Kpz.Profile.Scatter
