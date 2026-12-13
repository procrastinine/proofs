import Gacs.CA

/-!
# Finite relative entropy and a random map

Weights are real and can vanish. Absolute continuity is kept explicit
so that the formula for the logarithm is used only on positive entries.
We can expose the random seed at the output and then forget it.
-/

noncomputable section
open Finset Real

namespace Gacs.Erasure

variable {X Y W : Type*}

def entry (p q : ℝ) := p * log (p/q)

structure Valid (p q : X → ℝ) : Prop where
  left : ∀ x, 0 ≤ p x
  right : ∀ x, 0 ≤ q x
  ac : ∀ x, q x = 0 → p x = 0

theorem tangent {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ac : q = 0 → p = 0) (hr : 0 < r) :
    p * log r + (p - q*r) ≤ entry p q := by
  rcases hp.eq_or_lt with e | hp
  · rw [← e,entry]
    linarith [mul_nonneg hq hr.le]
  have hq' : 0 < q := lt_of_le_of_ne hq (fun e => hp.ne' (ac e.symm))
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
    (show 0 < q*r/p by positivity)) hp.le
  rw [log_div (by positivity) hp.ne', log_mul hq'.ne' hr.ne', mul_sub p (q*r/p),
    mul_div_cancel₀ _ hp.ne'] at h
  rw [entry, log_div hp.ne' hq'.ne']
  linarith

theorem log_sum {p q : X → ℝ} (h : Valid p q) (s : Finset X) :
    entry (∑ x ∈ s, p x) (∑ x ∈ s, q x) ≤ ∑ x ∈ s, entry (p x) (q x) := by
  have hp := sum_nonneg (s := s) fun x _ => h.left x
  have hq := sum_nonneg (s := s) fun x _ => h.right x
  rcases hp.eq_or_lt with he | hp
  · have hz := (sum_eq_zero_iff_of_nonneg (fun x _ => h.left x)).mp he.symm
    rw [← he, show ∑ x ∈ s, entry (p x) (q x) = 0 from
      sum_eq_zero (fun x hx => by simp [entry,hz x hx])]
    simp [entry]
  have hq' : 0 < ∑ x ∈ s, q x := by
    refine lt_of_le_of_ne hq ?_
    intro he
    have hz := (sum_eq_zero_iff_of_nonneg (fun x _ => h.right x)).mp he.symm
    exact hp.ne' (sum_eq_zero fun x hx => h.ac x (hz x hx))
  have h' := sum_le_sum (s := s) fun x _ =>
    tangent (h.left x) (h.right x) (h.ac x) (div_pos hp hq')
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul,
    mul_div_cancel₀ _ hq'.ne',sub_self, add_zero] at h'
  exact h'

variable [Fintype X] [Fintype Y] [Fintype W]

def kl (p q : X → ℝ) := ∑ x, entry (p x) (q x)

theorem nonneg {p q : X → ℝ} (h : Valid p q) (hp : ∑ x, p x = 1)
    (hq : ∑ x, q x = 1) : 0 ≤ kl p q := by
  have hh := log_sum h univ
  simpa [hp,hq,entry,kl] using hh

def push [DecidableEq Y] (f : X → Y) (p : X → ℝ) (y : Y) :=
  ∑ x ∈ univ.filter (fun x => f x = y), p x

omit [Fintype Y] in
theorem Valid.pushforward [DecidableEq Y] {p q : X → ℝ} (h : Valid p q) (f : X → Y) :
    Valid (push f p) (push f q) := by
  refine ⟨fun _ => sum_nonneg fun x _ => h.left x, fun _ => sum_nonneg fun x _ => h.right x,?_⟩
  intro y hy
  have hz := (sum_eq_zero_iff_of_nonneg (fun x _ => h.right x)).mp hy
  exact sum_eq_zero fun x hx => h.ac x (hz x hx)

theorem process [DecidableEq Y] {p q : X → ℝ} (h : Valid p q) (f : X → Y) :
    kl (push f p) (push f q) ≤ kl p q := by
  unfold kl push
  refine (sum_le_sum (s := univ) fun y _ => log_sum h
    (univ.filter (fun x => f x = y))).trans_eq ?_
  exact sum_fiberwise univ f _

theorem homogeneous {u : ℝ} (hu : 0 ≤ u) (p q : ℝ) :
    entry (u*p) (u*q) = u*entry p q := by
  rcases hu.eq_or_lt with e|hu
  · simp [← e,entry]
  rw [entry,entry,mul_div_mul_left _ _ hu.ne',mul_assoc]

def mix (u : W → ℝ) (p : W → X → ℝ) (x : X) := ∑ w, u w * p w x

theorem exposed {p q : W → X → ℝ} (h : ∀ w, Valid (p w) (q w))
    {u : W → ℝ} (hu : ∀ w, 0 ≤ u w) :
    kl (mix u p) (mix u q) ≤ ∑ w, u w * kl (p w) (q w) := by
  have hv (x : X) : Valid (fun w => u w * p w x) (fun w => u w * q w x) := by
    refine ⟨fun w => mul_nonneg (hu w) ((h w).left x),
      fun w => mul_nonneg (hu w) ((h w).right x),?_⟩
    intro w hw
    exact mul_eq_zero.mpr ((mul_eq_zero.mp hw).imp_right ((h w).ac x))
  refine (sum_le_sum (s := univ) fun x _ => log_sum (hv x) univ).trans_eq ?_
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  simp only [kl, mul_sum, homogeneous (hu w)]

theorem push_sum [DecidableEq Y] (p : X → ℝ) (f : X → Y) :
    ∑ y, push f p y = ∑ x, p x := sum_fiberwise univ f p

theorem push_comp {Z : Type*} [DecidableEq Y] [DecidableEq Z]
    (f : X → Y) (g : Y → Z) (p : X → ℝ) :
    push (g ∘ f) p = push g (push f p) := by
  funext z
  rw [push, ← sum_fiberwise _ f, push, sum_filter]
  apply sum_congr rfl
  intro y _
  by_cases h : g y = z
  · rw [ite_eq_left h, push]
    congr 1
    ext x
    simp only [mem_filter,Function.comp_apply]
    grind
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro x hx
    simp only [mem_filter,Function.comp_apply] at hx
    grind

end Gacs.Erasure
