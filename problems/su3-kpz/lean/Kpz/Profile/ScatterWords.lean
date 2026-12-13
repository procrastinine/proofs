import Kpz.Profile.ScatterRTT

/-!
# A filtration of the exchange algebra

The linear coefficient has weight one and the constant coefficient
weight two. Each RTT commutator has strictly smaller weight than the
two letters it replaces. Thus the error from transposing two adjacent
letters in a moment is determined by moments of smaller weight.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix

namespace Kpz.Profile.Scatter

inductive OrderTerm where
  | linear
  | constant

structure Letter (d : Type) where
  mode : OrderTerm
  i : d
  j : d

variable {d A : Type} [DecidableEq d] [Ring A]

def Letter.weight (x : Letter d) : ℕ :=
  match x.mode with
  | .linear => 1
  | .constant => 2

def weight (w : List (Letter d)) : ℕ := (w.map Letter.weight).sum

lemma weight_nil : weight ([] : List (Letter d)) = 0 := rfl

lemma weight_cons (x : Letter d) (w : List (Letter d)) :
    weight (x :: w) = x.weight + weight w := by simp [weight]

lemma weight_append (u v : List (Letter d)) :
    weight (u ++ v) = weight u + weight v := by simp [weight]

/-- The non-leading coefficients of a monic quadratic matrix polynomial. -/
structure Pencil (d A : Type) where
  S : Matrix d d A
  C : Matrix d d A

namespace Pencil

def entry (P : Pencil d A) (x : Letter d) : A :=
  match x.mode with
  | .linear => P.S x.i x.j
  | .constant => P.C x.i x.j

def word (P : Pencil d A) (w : List (Letter d)) : A := (w.map P.entry).prod

lemma word_nil (P : Pencil d A) : P.word [] = 1 := rfl

lemma word_cons (P : Pencil d A) (x : Letter d) (w : List (Letter d)) :
    P.word (x :: w) = P.entry x * P.word w := by simp [word]

lemma word_append (P : Pencil d A) (u v : List (Letter d)) :
    P.word (u ++ v) = P.word u * P.word v := by simp [word]

variable {P Q : Pencil d A} {φ ψ : A →+ ℂ} {n : ℕ}

def Agree (P Q : Pencil d A) (φ ψ : A →+ ℂ) (n : ℕ) : Prop :=
  ∀ w, weight w < n → φ (P.word w) = ψ (Q.word w)

variable (h : Agree P Q φ ψ n)
include h

private lemma one_letter (u v : List (Letter d)) (x : Letter d)
    (hw : weight u + x.weight + weight v < n) :
    φ (P.word u * P.entry x * P.word v) = ψ (Q.word u * Q.entry x * Q.word v) := by
  rw [mul_assoc, mul_assoc, ← word_cons, ← word_cons, ← word_append, ← word_append]
  exact h _ (by rw [weight_append, weight_cons]; omega)

private lemma two_letters (u v : List (Letter d)) (x y : Letter d)
    (hw : weight u + x.weight + y.weight + weight v < n) :
    φ (P.word u * (P.entry x * P.entry y) * P.word v) =
      ψ (Q.word u * (Q.entry x * Q.entry y) * Q.word v) := by
  simp only [mul_assoc, ← word_cons, ← word_append]
  exact h _ (by rw [weight_append, weight_cons, weight_cons]; omega)

private lemma bracket_term (u v : List (Letter d)) (x : Letter d) (b : Prop) [Decidable b]
    (hw : weight u + x.weight + weight v < n) :
    φ (P.word u * (if b then P.entry x else 0) * P.word v) =
      ψ (Q.word u * (if b then Q.entry x else 0) * Q.word v) := by
  by_cases hb : b
  · simpa only [hb, ite_true] using one_letter h u v x hw
  simp [hb]

variable (hp : RTT P.S P.C) (hq : RTT Q.S Q.C)
include hp hq

private lemma commutator_forward (u v : List (Letter d)) (i j : d) (y : Letter d)
    (hw : weight u + 1 + y.weight + weight v ≤ n) :
    φ (P.word u * (P.S i j * P.entry y - P.entry y * P.S i j) * P.word v) =
      ψ (Q.word u * (Q.S i j * Q.entry y - Q.entry y * Q.S i j) * Q.word v) := by
  obtain ⟨m, k, l⟩ := y
  have a := bracket_term h u v ⟨m, k, j⟩ (i = l) (by cases m <;> simp only [Letter.weight] at hw ⊢ <;> omega)
  have b := bracket_term h u v ⟨m, i, l⟩ (k = j) (by cases m <;> simp only [Letter.weight] at hw ⊢ <;> omega)
  cases m
  · simp only [entry, hp.linear i j k l, hq.linear i j k l, mul_sub, sub_mul, map_sub]
    exact congrArg₂ (· - ·) a b
  · simp only [entry, hp.mixed i j k l, hq.mixed i j k l, mul_sub, sub_mul, map_sub]
    exact congrArg₂ (· - ·) a b

lemma commutator (u v : List (Letter d)) (x y : Letter d)
    (hw : weight u + x.weight + y.weight + weight v ≤ n) :
    φ (P.word u * (P.entry x * P.entry y - P.entry y * P.entry x) * P.word v) =
      ψ (Q.word u * (Q.entry x * Q.entry y - Q.entry y * Q.entry x) * Q.word v) := by
  obtain ⟨m, i, j⟩ := x
  cases m
  · exact commutator_forward h hp hq u v i j y hw
  obtain ⟨m, k, l⟩ := y
  cases m
  · rw [← neg_sub, ← neg_sub (Q.entry _ * Q.entry _), mul_neg, mul_neg, neg_mul, neg_mul,
      map_neg, map_neg]
    exact congrArg Neg.neg (commutator_forward h hp hq u v k l ⟨.constant, i, j⟩
      (by simp only [Letter.weight] at *; omega))
  simp only [entry, hp.constant, hq.constant, mul_sub, sub_mul, map_sub]
  exact congrArg₂ (· - ·)
    (two_letters h u v ⟨.constant, k, j⟩ ⟨.linear, i, l⟩
      (by simp only [Letter.weight] at *; omega))
    (two_letters h u v ⟨.linear, k, j⟩ ⟨.constant, i, l⟩
      (by simp only [Letter.weight] at *; omega))

lemma swap (u v : List (Letter d)) (x y : Letter d)
    (hw : weight u + x.weight + y.weight + weight v ≤ n)
    (he : φ (P.word (u ++ y :: x :: v)) = ψ (Q.word (u ++ y :: x :: v))) :
    φ (P.word (u ++ x :: y :: v)) = ψ (Q.word (u ++ x :: y :: v)) := by
  have hc := commutator h hp hq u v x y hw
  simp only [word_append, word_cons, mul_sub, sub_mul, map_sub, mul_assoc] at hc he ⊢
  rw [he] at hc
  exact sub_left_inj.mp hc

end Pencil

end Kpz.Profile.Scatter
