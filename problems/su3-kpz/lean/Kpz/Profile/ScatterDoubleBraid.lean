import Kpz.Profile.ScatterFourPairs

/-!
# Reversing two pairs before or after an exchange

There are four adjacent exchanges in a block interchange. Two
applications of the braid relation move either internal reversal
from one side of that interchange to the other.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix

namespace Kpz.Profile.Scatter.Braid

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P Q R : ℂ → Mat ι}
  {a b c e : ℂ}

def Law (P Q : ℂ → Mat ι) : Prop :=
  ∀ {a b c : ℂ}, |(a-b).re| < 1 → |(b-c).re| < 1 → |(a-c).re| < 1 →
    P (b-c) * Q (a-c) * P (a-b) = Q (a-b) * P (a-c) * Q (b-c)

lemma Law.flip (h : Law P Q) : Law Q P := by
  intro a b c ha hb hc
  have h' := h (a := -c) (b := -b) (c := -a)
  simp only [neg_sub_neg] at h'
  exact (h' hb ha hc).symm

lemma Law.tail (h : Law P Q) (ha : |(a-b).re| < 1) (hb : |(b-c).re| < 1)
    (hc : |(a-c).re| < 1) (T : Mat ι) :
    P (b-c) * (Q (a-c) * (P (a-b) * T)) = Q (a-b) * (P (a-c) * (Q (b-c) * T)) := by
  simp only [← Matrix.mul_assoc]
  rw [h ha hb hc]

def cross (P Q R : ℂ → Mat ι) (a b c e : ℂ) :=
  Q (a-e) * (P (a-c) * (R (b-e) * Q (b-c)))

def reverse (P R : ℂ → Mat ι) (x y : ℂ) := P x * R y

structure Near (a b c e : ℂ) : Prop where
  ab : |(a-b).re| < 1
  ac : |(a-c).re| < 1
  ae : |(a-e).re| < 1
  bc : |(b-c).re| < 1
  be : |(b-e).re| < 1
  ce : |(c-e).re| < 1

lemma distance_symm (h : |(a-b).re| < 1) : |(b-a).re| < 1 := by
  rwa [← neg_sub a b, Complex.neg_re, abs_neg]

lemma Near.first (h : Near a b c e) : Near b a c e :=
  ⟨distance_symm h.ab, h.bc,h.be,h.ac,h.ae,h.ce⟩

lemma Near.last (h : Near a b c e) : Near a b e c :=
  ⟨h.ab,h.ae,h.ac,h.be,h.bc,distance_symm h.ce⟩

variable (hl : Law P Q) (hr : Law Q R) (hf : ∀ x y, Commute (P x) (R y))
include hl hr

include hf in
lemma first_pair (h : Near a b c e) :
    R (a-b) * cross P Q R a b c e = cross P Q R b a c e * P (a-b) := by
  rw [cross, cross, ← Matrix.mul_assoc (P (a-c)), (hf _ _).eq, Matrix.mul_assoc (R (b-e))]
  have ht := hr.tail h.ab h.be h.ae (P (a-c) * Q (b-c))
  rw [← ht, ← Matrix.mul_assoc (Q (a-b)), ← hl h.ab h.bc h.ac, Matrix.mul_assoc (P (b-c)),
    ← Matrix.mul_assoc (R (a-e)), ← (hf _ _).eq]
  simp only [Matrix.mul_assoc]

lemma last_pair (h : Near a b c e) :
    P (c-e) * cross P Q R a b c e = cross P Q R a b e c * R (c-e) := by
  rw [cross, cross, hl.tail h.ac h.ce h.ae, ← Matrix.mul_assoc (Q (c-e)),
    hr h.bc h.ce h.be]
  simp only [Matrix.mul_assoc]

include hf in
lemma reversal (h : Near a b c e) :
    reverse P R (c-e) (a-b) * cross P Q R a b c e =
      cross P Q R b a e c * reverse P R (a-b) (c-e) := by
  rw [reverse, reverse, Matrix.mul_assoc, first_pair hl hr hf h, ← Matrix.mul_assoc,
    last_pair hl hr h.first, Matrix.mul_assoc, ← (hf _ _).eq]

end Kpz.Profile.Scatter.Braid
