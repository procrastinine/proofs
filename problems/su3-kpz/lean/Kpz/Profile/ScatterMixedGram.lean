import Kpz.Profile.ScatterUniversal

/-!
# Paired spans at conjugate parameters

For complex shifts the adjoint of a coefficient preserves the paired
span at the conjugate shift in the opposite order. Pairing the two spans
against each other gives a linear interchange and its adjoint.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.Lax

namespace Kpz.Profile.Scatter

variable {ι d : Type} [Fintype ι] [DecidableEq ι] [DecidableEq d]

def MixedGram (R T : RelationSpace ι) : Prop :=
  ∀ p ∈ R, ∀ q ∈ T, star p.1 ⬝ᵥ q.2 = star p.2 ⬝ᵥ q.1

theorem mixed_gram {P Q P' Q' : Pencil d (Matrix ι ι ℂ)} {ξ : ι → ℂ}
    (hm : ∀ w, vectorState ξ (P'.word w) = vectorState ξ (Q'.word w))
    (had : ∀ x, Related (P'.paired Q' ξ ξ) (Q.entry x)ᴴ (P.entry x)ᴴ) :
    MixedGram (P.paired Q ξ ξ) (P'.paired Q' ξ ξ) := by
  intro p hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨w, rfl⟩ := hp
    induction w with
    | nil =>
      simp only [Pencil.word_nil, one_mulVec]
      exact fun q hq => (Pencil.paired_moment hm q hq).symm
    | cons x w ih =>
      intro q hq
      change star (P.word (x :: w) *ᵥ ξ) ⬝ᵥ q.2 = star (Q.word (x :: w) *ᵥ ξ) ⬝ᵥ q.1
      rw [Pencil.word_cons, Pencil.word_cons, ← mulVec_mulVec, ← mulVec_mulVec,
        dot_mulVec_conj, dot_mulVec_conj (Q.entry x)]
      exact ih _ (had x q hq)
  | zero => simp
  | add p q _ _ hp hq =>
    intro r hr
    simp only [Prod.fst_add, Prod.snd_add, star_add, add_dotProduct, hp r hr, hq r hr]
  | smul c p _ hp =>
    intro r hr
    simp only [Prod.smul_fst, Prod.smul_snd, star_smul, smul_dotProduct, hp r hr]

def Realizes (V : Matrix ι ι ℂ) (R : RelationSpace ι) : Prop :=
  ∀ p ∈ R, V *ᵥ p.1 = p.2

lemma Realizes.unique {R : RelationSpace ι} {V W : Matrix ι ι ℂ}
    (hv : Realizes V R) (hw : Realizes W R) (hd : FullDomain R) : V = W := by
  apply Matrix.ext_of_mulVec_single
  intro i
  obtain ⟨y, hy⟩ := hd (Pi.single i 1)
  exact (hv _ hy).trans (hw _ hy).symm

theorem mixed_graph {R T : RelationSpace ι} (hg : MixedGram R T)
    (hd : FullDomain R) (ht : FullDomain T) :
    ∃ V : Matrix ι ι ℂ, Realizes V R ∧ Realizes Vᴴ T := by
  choose y hy using fun i : ι => hd (Pi.single i 1)
  let V : Matrix ι ι ℂ := Matrix.of fun i j => y j i
  have h : Realizes Vᴴ T := by
    intro q hq
    funext i
    change star (y i) ⬝ᵥ q.1 = q.2 i
    rw [← hg _ (hy i) q hq]
    simp
  refine ⟨V, ?_, h⟩
  intro p hp
  funext i
  obtain ⟨y', hy'⟩ := ht (Pi.single i 1)
  have he : Vᴴ *ᵥ Pi.single i 1 = y' := h _ hy'
  have he' : star p.1 ⬝ᵥ y' = star p.2 ⬝ᵥ Pi.single i 1 := hg p hp _ hy'
  rw [← he, ← dot_mulVec_conj] at he'
  simpa using congrArg star he'

lemma Realizes.paired {P Q : Pencil d (Matrix ι ι ℂ)} {ξ : ι → ℂ}
    {V : Matrix ι ι ℂ}
    (hv : V *ᵥ ξ = ξ) (hs : Intertwines V P.S Q.S) (hc : Intertwines V P.C Q.C) :
    Realizes V (P.paired Q ξ ξ) := by
  intro p hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨w, rfl⟩ := hp
    change V *ᵥ P.word w *ᵥ ξ = Q.word w *ᵥ ξ
    induction w with
    | nil => simpa only [Pencil.word_nil, one_mulVec] using hv
    | cons x w ih =>
      have he : V * P.entry x = Q.entry x * V := by
        obtain ⟨m, i, j⟩ := x
        cases m
        · exact hs i j
        exact hc i j
      rw [Pencil.word_cons, Pencil.word_cons, ← mulVec_mulVec, mulVec_mulVec, he,
        ← mulVec_mulVec, ih, mulVec_mulVec]
  | zero => simp
  | add p q _ _ hp hq => simp only [Prod.fst_add, Prod.snd_add, mulVec_add, hp, hq]
  | smul c p _ hp => simp only [Prod.smul_fst, Prod.smul_snd, mulVec_smul, hp]

end Kpz.Profile.Scatter
