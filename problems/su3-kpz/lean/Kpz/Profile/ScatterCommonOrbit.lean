import Kpz.Profile.ScatterBiMoments
import Kpz.Profile.ScatterMonodromy

/-!
# An orbit in two auxiliary spaces

A common word applied to two distinguished vectors gives a pair of
vectors, one in each space. Their linear span retains this relation
when the dimensions differ. If the moment functionals agree and the
adjoint letters preserve this span, both vector components have the
same inner products.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.Lax

namespace Kpz.Profile.Scatter

variable {ι κ d : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype d] [LinearOrder d]

namespace Pencil

variable (P : Pencil d (Matrix ι ι ℂ)) (Q : Pencil d (Matrix κ κ ℂ))
  (x : ι → ℂ) (y : κ → ℂ)

def commonOrbit : Submodule ℂ ((ι → ℂ) × (κ → ℂ)) :=
  Submodule.span ℂ (Set.range fun w : List (Letter d) => (P.word w *ᵥ x, Q.word w *ᵥ y))

lemma common_word (w : List (Letter d)) :
    (P.word w *ᵥ x, Q.word w *ᵥ y) ∈ P.commonOrbit Q x y :=
  Submodule.subset_span ⟨w,rfl⟩

lemma common_seed : (x,y) ∈ P.commonOrbit Q x y := by
  simpa only [word_nil, one_mulVec] using P.common_word Q x y []

variable {P Q x y}

lemma common_step (l : Letter d) {p : (ι → ℂ) × (κ → ℂ)}
    (hp : p ∈ P.commonOrbit Q x y) :
    (P.entry l *ᵥ p.1, Q.entry l *ᵥ p.2) ∈ P.commonOrbit Q x y := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨w,rfl⟩ := hp
    have he := P.common_word Q x y (l :: w)
    rw [word_cons, word_cons, ← mulVec_mulVec, ← mulVec_mulVec] at he
    exact he
  | zero =>
    rw [Prod.fst_zero, Prod.snd_zero, mulVec_zero, mulVec_zero]
    exact Submodule.zero_mem _
  | add p q _ _ hp hq =>
    rw [Prod.fst_add, Prod.snd_add, mulVec_add, mulVec_add]
    exact Submodule.add_mem _ hp hq
  | smul c p _ hp =>
    rw [Prod.smul_fst, Prod.smul_snd, mulVec_smul, mulVec_smul]
    exact Submodule.smul_mem _ c hp

lemma common_range {W : Submodule ℂ (κ → ℂ)} (hy : y ∈ W)
    (hs : Stable W Q.S) (hc : Stable W Q.C)
    {p : (ι → ℂ) × (κ → ℂ)} (hp : p ∈ P.commonOrbit Q x y) : p.2 ∈ W := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨w,rfl⟩ := hp
    change Q.word w *ᵥ y ∈ W
    induction w with
    | nil => rwa [word_nil, one_mulVec]
    | cons l w ih =>
      rw [word_cons, ← mulVec_mulVec]
      obtain ⟨m,i,j⟩ := l
      cases m
      · exact hs i j _ ih
      exact hc i j _ ih
  | zero => exact W.zero_mem
  | add p q _ _ hp hq => exact W.add_mem hp hq
  | smul c p _ hp => exact W.smul_mem c hp

lemma common_moment
    (hm : ∀ w, vectorState x (P.word w) = vectorState y (Q.word w))
    {p : (ι → ℂ) × (κ → ℂ)} (hp : p ∈ P.commonOrbit Q x y) :
    star x ⬝ᵥ p.1 = star y ⬝ᵥ p.2 := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨w,rfl⟩ := hp
    exact hm w
  | zero => simp
  | add p q _ _ hp hq => simp only [Prod.fst_add, Prod.snd_add, dotProduct_add, hp, hq]
  | smul c p _ hp => simp only [Prod.smul_fst, Prod.smul_snd, dotProduct_smul, hp]

def ClosedAdjoints (P : Pencil d (Matrix ι ι ℂ)) (Q : Pencil d (Matrix κ κ ℂ))
    (x : ι → ℂ) (y : κ → ℂ) : Prop :=
  ∀ l : Letter d, ∀ p ∈ P.commonOrbit Q x y,
    ((P.entry l)ᴴ *ᵥ p.1, (Q.entry l)ᴴ *ᵥ p.2) ∈ P.commonOrbit Q x y

lemma common_gram
    (hm : ∀ w, vectorState x (P.word w) = vectorState y (Q.word w))
    (had : P.ClosedAdjoints Q x y) :
    ∀ p ∈ P.commonOrbit Q x y, ∀ q ∈ P.commonOrbit Q x y,
      star p.1 ⬝ᵥ q.1 = star p.2 ⬝ᵥ q.2 := by
  intro p hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨w,rfl⟩ := hp
    induction w with
    | nil =>
      simp only [word_nil, one_mulVec]
      exact fun _ h => common_moment hm h
    | cons l w ih =>
      intro q hq
      change star (P.word (l :: w) *ᵥ x) ⬝ᵥ q.1 = star (Q.word (l :: w) *ᵥ y) ⬝ᵥ q.2
      rw [word_cons, word_cons, ← mulVec_mulVec, ← mulVec_mulVec, dot_mulVec_conj,
        dot_mulVec_conj (Q.entry l)]
      exact ih _ (had l q hq)
  | zero => simp
  | add p q _ _ hp hq =>
    intro r hr
    simp only [Prod.fst_add, Prod.snd_add, star_add, add_dotProduct, hp r hr, hq r hr]
  | smul c p _ hp =>
    intro r hr
    simp only [Prod.smul_fst, Prod.smul_snd, star_smul, smul_dotProduct, hp r hr]

end Pencil

end Kpz.Profile.Scatter
