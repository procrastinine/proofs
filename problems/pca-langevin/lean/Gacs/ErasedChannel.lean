import Gacs.RelativeEntropy
import Gacs.Erasure

/-!
# Entropy contraction from erasure before an arbitrary update

Neither the residual updates nor the maps for individual seeds need
preserve the reference law. Once the randomness is fixed the output
only needs to ignore the erased input coordinates.
-/

noncomputable section
open Finset

namespace Gacs.Erasure

variable {I A Y W : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    [Fintype Y] [DecidableEq Y] [Fintype W]

def mask (z : A) (S : Finset I) (x : I → A) (i : I) := if i ∈ S then x i else z

def info (z : A) (p q : (I → A) → ℝ) (S : Finset I) :=
  kl (push (mask z S) p) (push (mask z S) q)

@[simp] theorem mask_full (z : A) (p : (I → A) → ℝ) : push (mask z univ) p = p := by
  have he : mask z (univ : Finset I) = id := by ext; simp [mask]
  rw [he]
  ext x
  simp [push,sum_filter]

@[simp] theorem info_full (z : A) (p q : (I → A) → ℝ) : info z p q univ = kl p q := by
  simp [info]

def update (u : W → ℝ) (f : W → (I → A) → Y) (p : (I → A) → ℝ) :=
  mix u (fun w => push (f w) p)

def Ignores (f : (I → A) → Y) (S : Finset I) :=
  ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y

omit [Fintype I] [Fintype A] [DecidableEq A] [Fintype Y] [DecidableEq Y] in
theorem Ignores.compose {f : (I → A) → Y} {S : Finset I}
    (h : Ignores f S) (z : A) : f = f ∘ mask z S := by
  funext x
  apply h
  intro i hi
  simp [mask,hi]

theorem ignores_bound {p q : (I → A) → ℝ} (h : Valid p q) (z : A)
    {f : (I → A) → Y} {S : Finset I} (hf : Ignores f S) :
    kl (push f p) (push f q) ≤ info z p q S := by
  rw [hf.compose z,push_comp,push_comp]
  exact process (h.pushforward _) _

def Retention (u : W → ℝ) (keep : W → Finset I) (b : ℝ) :=
  ∀ S : Finset I, (∑ w ∈ univ.filter (fun w => keep w = S), u w) =
    coins b (Fintype.card I) S.card

theorem average (u : W → ℝ) (keep : W → Finset I) {b : ℝ}
    (hp : Retention u keep b) (F : Finset I → ℝ) :
    ∑ w, u w * F (keep w) =
      ∑ S ∈ (univ : Finset I).powerset, coins b (Fintype.card I) S.card * F S := by
  have he : (univ : Finset I).powerset = univ := by ext; simp
  rw [he, ← sum_fiberwise _ keep]
  apply sum_congr rfl
  intro S _
  rw [← hp, sum_mul]
  apply sum_congr rfl
  intro w hw
  rw [(mem_filter.mp hw).2]

theorem contract [Nonempty I] {p q : (I → A) → ℝ} (h : Valid p q)
    (hp : ∑ x, p x = 1) (hq : ∑ x, q x = 1) (z : A)
    {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (atp : Factors univ (info z p q) a)
    {u : W → ℝ} (hu : ∀ w, 0 ≤ u w) {keep : W → Finset I}
    (hk : Retention u keep b) {f : W → (I → A) → Y} (hf : ∀ w, Ignores (f w) (keep w)) :
    kl (update u f p) (update u f q) ≤ (1 - a*b) * kl p q := by
  have nn : 0 ≤ info z p q univ := by rw [info_full]; exact nonneg h hp hq
  refine (exposed (fun w => h.pushforward (f w)) hu).trans ?_
  have hh := sum_le_sum (s := univ) fun w _ =>
    mul_le_mul_of_nonneg_left (ignores_bound h z (hf w)) (hu w)
  rw [average u keep hk] at hh
  have ht := independent univ_nonempty ha ha' nn atp hb hb'
  rw [info_full, card_univ] at ht
  exact hh.trans ht

end Gacs.Erasure
