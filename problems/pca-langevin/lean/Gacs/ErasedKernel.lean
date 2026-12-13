import Gacs.ErasedChannel

/-!
# Exposure of random stochastic kernels

The entries of the conditional output can themselves be probabilities.
This permits an explicit factorization of positive cellular automata
without drawing a table of random outputs for each possible input.
-/

noncomputable section

namespace Gacs.Erasure

open Finset

variable {I A W X Y : Type*} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype W] [Fintype X] [Fintype Y]

structure Stochastic (K : X → Y → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ K x y
  total : ∀ x, ∑ y, K x y = 1

omit [Fintype X] in
theorem Stochastic.scale {K : X → Y → ℝ} (hK : Stochastic K)
    (p q : X → ℝ) (h : Valid p q) (y : Y) :
    Valid (fun x => p x * K x y) (fun x => q x * K x y) := by
  refine ⟨fun x => mul_nonneg (h.left x) (hK.nonneg _ _),
    fun x => mul_nonneg (h.right x) (hK.nonneg _ _), ?_⟩
  intro x e
  exact mul_eq_zero.mpr ((mul_eq_zero.mp e).imp_left (h.ac x))

theorem Stochastic.valid {K : X → Y → ℝ} (hK : Stochastic K)
    {p q : X → ℝ} (h : Valid p q) : Valid (mix p K) (mix q K) := by
  refine ⟨fun y => sum_nonneg (fun x _ => (hK.scale p q h y).left x),
    fun y => sum_nonneg (fun x _ => (hK.scale p q h y).right x), ?_⟩
  intro y e
  have v := hK.scale p q h y
  have hz := (sum_eq_zero_iff_of_nonneg (fun x _ => v.right x)).mp e
  exact sum_eq_zero fun x hx => v.ac x (hz x hx)

theorem Stochastic.bound {K : X → Y → ℝ} (hK : Stochastic K)
    {p q : X → ℝ} (h : Valid p q) : kl (mix p K) (mix q K) ≤ kl p q := by
  refine (sum_le_sum (s := univ) fun y _ => log_sum (hK.scale p q h y) univ).trans_eq ?_
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro x _
  calc
    _ = ∑ y, K x y * entry (p x) (q x) := by
      refine sum_congr rfl ?_
      intro y _
      rw [mul_comm (p x), mul_comm (q x), homogeneous (hK.nonneg _ _)]
    _ = _ := by rw [← sum_mul, hK.total, one_mul]

omit [Fintype Y] in
theorem ignored_mix (z : A) {K : (I → A) → Y → ℝ} {S : Finset I}
    (hK : Ignores K S) (p : (I → A) → ℝ) :
    mix p K = mix (push (mask z S) p) K := by
  funext y
  rw [mix, ← sum_fiberwise _ (mask z S), mix]
  apply sum_congr rfl
  intro x _
  rw [push,sum_mul]
  refine sum_congr rfl ?_
  intro u hu
  have e := (mem_filter.mp hu).2
  rw [← e]
  have eu : K u = K (mask z S u) := congrFun (hK.compose z) u
  rw [eu]

theorem kernel_bound [Nonempty I] {p q : (I → A) → ℝ} (h : Valid p q)
    (hp : ∑ x, p x = 1) (hq : ∑ x, q x = 1) (z : A)
    {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (atp : Factors univ (info z p q) a)
    {u : W → ℝ} (hu : ∀ w, 0 ≤ u w) {keep : W → Finset I}
    (hk : Retention u keep b) {f : W → (I → A) → Y → ℝ}
    (hs : ∀ w, Stochastic (f w)) (hf : ∀ w, Ignores (f w) (keep w)) :
    kl (fun y => ∑ w, u w * mix p (f w) y) (fun y => ∑ w, u w * mix q (f w) y)
      ≤ (1 - a*b) * kl p q := by
  have nn : 0 ≤ info z p q univ := by rw [info_full]; exact nonneg h hp hq
  refine (exposed (fun w => (hs w).valid h) hu).trans ?_
  have hh := sum_le_sum (s := univ) fun w _ =>
    mul_le_mul_of_nonneg_left (show kl (mix p (f w)) (mix q (f w)) ≤
        info z p q (keep w) by
      rw [ignored_mix z (hf w) p, ignored_mix z (hf w) q]
      exact (hs w).bound (h.pushforward _)) (hu w)
  rw [average u keep hk] at hh
  have ht := independent univ_nonempty ha ha' nn atp hb hb'
  rw [info_full, card_univ] at ht
  exact hh.trans ht

end Gacs.Erasure
