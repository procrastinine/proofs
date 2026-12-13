import Kpz.Profile.ScatterHighest

/-!
# Comparing moments across different matrix dimensions

The direct product of two coefficient rings permits a common
highest-weight calculation even when the two auxiliary spaces have
different dimensions. Projecting to either coordinate gives the
same highest moments.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix

namespace Kpz.Profile.Scatter.Pencil

variable {d A B : Type} [LinearOrder d] [Ring A] [Ring B]
  {P : Pencil d A} {Q : Pencil d B}
  {φ : A →+ ℂ} {ψ : B →+ ℂ} {w : Letter d → ℂ}

def together (P : Pencil d A) (Q : Pencil d B) : Pencil d (A × B) where
  S := Matrix.of fun i j => (P.S i j, Q.S i j)
  C := Matrix.of fun i j => (P.C i j, Q.C i j)

lemma together_RTT (hp : RTT P.S P.C) (hq : RTT Q.S Q.C) :
    RTT (P.together Q).S (P.together Q).C := by
  refine ⟨?_, ?_, fun i j k l => Prod.ext (hp.constant i j k l) (hq.constant i j k l)⟩
  · intro i j k l
    have h₁ := hp.linear i j k l
    have h₂ := hq.linear i j k l
    split_ifs at * <;> exact Prod.ext h₁ h₂
  intro i j k l
  have h₁ := hp.mixed i j k l
  have h₂ := hq.mixed i j k l
  split_ifs at * <;> exact Prod.ext h₁ h₂

lemma entry_together (P : Pencil d A) (Q : Pencil d B) (x : Letter d) :
    (P.together Q).entry x = (P.entry x, Q.entry x) := by
  obtain ⟨m,i,j⟩ := x
  cases m <;> rfl

lemma word_together (P : Pencil d A) (Q : Pencil d B) (v : List (Letter d)) :
    (P.together Q).word v = (P.word v, Q.word v) := by
  induction v with
  | nil => rfl
  | cons x v ih =>
    rw [word_cons, entry_together, ih, word_cons P, word_cons Q]
    rfl

lemma Highest.together_left (h : P.Highest φ w) (Q : Pencil d B) :
    (P.together Q).Highest (φ.comp (AddMonoidHom.fst A B)) w := by
  refine ⟨h.unit, fun x hx Z => ?_, fun x hx Z => ?_⟩
  · rw [entry_together]
    exact h.left x hx Z.1
  rw [entry_together]
  exact h.right x hx Z.1

lemma Highest.together_right (h : Q.Highest ψ w) (P : Pencil d A) :
    (P.together Q).Highest (ψ.comp (AddMonoidHom.snd A B)) w := by
  refine ⟨h.unit, fun x hx Z => ?_, fun x hx Z => ?_⟩
  · rw [entry_together]
    exact h.left x hx Z.2
  rw [entry_together]
  exact h.right x hx Z.2

theorem equal_moments_of_highest (hp : RTT P.S P.C) (hq : RTT Q.S Q.C)
    (ha : P.Highest φ w) (hb : Q.Highest ψ w) (v : List (Letter d)) :
    φ (P.word v) = ψ (Q.word v) := by
  have h := together_RTT (P := P) (Q := Q) hp hq
  have hm := equal_moments h h (ha.together_left Q) (hb.together_right P) v
  rw [word_together] at hm
  exact hm

end Kpz.Profile.Scatter.Pencil
