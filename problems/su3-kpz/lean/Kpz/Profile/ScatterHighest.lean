import Kpz.Profile.ScatterWords

/-!
# Equality of all highest-weight moments

A letter acting diagonally or vanishing on the left reduces a moment
immediately. Every other letter can be moved to the right until it
annihilates the ket. The preceding commutator calculation controls the
difference by moments of smaller weight. In particular the recursion
requires only a common highest weight and the RTT relations.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace Kpz.Profile.Scatter.Pencil

variable {d A : Type} [LinearOrder d] [Ring A]
  {P Q : Pencil d A} {φ ψ : A →+ ℂ} {w : Letter d → ℂ}

structure Highest (P : Pencil d A) (φ : A →+ ℂ) (w : Letter d → ℂ) : Prop where
  unit : φ 1 = 1
  left : ∀ x : Letter d, x.i ≤ x.j → ∀ Z, φ (P.entry x * Z) = w x * φ Z
  right : ∀ x : Letter d, x.j < x.i → ∀ Z, φ (Z * P.entry x) = 0

variable (hp : RTT P.S P.C) (hq : RTT Q.S Q.C)
  (ha : Highest P φ w) (hb : Highest Q ψ w)

include hp hq ha hb

private lemma move {n : ℕ} (h : Agree P Q φ ψ n) (x : Letter d) (hx : x.j < x.i)
    (u v : List (Letter d)) (hw : weight u + x.weight + weight v ≤ n) :
    φ (P.word (u ++ x :: v)) = ψ (Q.word (u ++ x :: v)) := by
  induction v generalizing u with
  | nil =>
    simp only [word_append, word_cons, word_nil, mul_one, ha.right x hx, hb.right x hx]
  | cons y v ih =>
    rw [weight_cons] at hw
    apply swap h hp hq u v x y (by omega)
    have hw' : weight (u ++ [y]) + x.weight + weight v ≤ n := by
      rw [weight_append, weight_cons, weight_nil]
      omega
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using ih (u ++ [y]) hw'

private lemma agree_succ {n : ℕ} (h : Agree P Q φ ψ n) : Agree P Q φ ψ (n + 1) := by
  intro v hv
  cases v with
  | nil => rw [word_nil, word_nil, ha.unit, hb.unit]
  | cons x v =>
    rw [weight_cons] at hv
    rcases le_or_gt x.i x.j with hx | hx
    · rw [word_cons, word_cons, ha.left x hx, hb.left x hx]
      have hw : 0 < x.weight := by unfold Letter.weight; split <;> decide
      rw [h v (by omega)]
    exact move hp hq ha hb h x hx [] v (by rw [weight_nil]; omega)

theorem equal_moments (v : List (Letter d)) :
    φ (P.word v) = ψ (Q.word v) := by
  have h : ∀ n, Agree P Q φ ψ n := by
    intro n
    induction n with
    | zero => intro u hu; omega
    | succ n ih => exact agree_succ hp hq ha hb ih
  exact h _ v (Nat.lt_succ_self _)

end Kpz.Profile.Scatter.Pencil
