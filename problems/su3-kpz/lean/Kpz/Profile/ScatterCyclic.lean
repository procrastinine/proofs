import Kpz.Profile.ScatterGraph

/-!
# From highest-weight moments to a unitary interchange

The simultaneous span of words applied to the two distinguished
vectors is invariant under each pair of generators. If the adjoints
also preserve this span, equality of the highest-weight moments extends
to equality of every Gram matrix. A cyclic first component then gives
a unitary which intertwines all the coefficients.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.Lax

namespace Kpz.Profile.Scatter

variable {ι d : Type} [Fintype ι] [DecidableEq ι] [DecidableEq d]

def vectorState (ξ : ι → ℂ) : Matrix ι ι ℂ →+ ℂ where
  toFun A := star ξ ⬝ᵥ A *ᵥ ξ
  map_zero' := by simp
  map_add' := by intro A B; rw [add_mulVec, dotProduct_add]

namespace Pencil

variable (P Q : Pencil d (Matrix ι ι ℂ)) (ξ η : ι → ℂ)

def paired : RelationSpace ι :=
  Submodule.span ℂ (Set.range fun w : List (Letter d) =>
    (P.word w *ᵥ ξ, Q.word w *ᵥ η))

lemma paired_word (w : List (Letter d)) :
    (P.word w *ᵥ ξ, Q.word w *ᵥ η) ∈ paired P Q ξ η :=
  Submodule.subset_span ⟨w, rfl⟩

lemma paired_vector : (ξ, η) ∈ paired P Q ξ η := by
  simpa only [word_nil, one_mulVec] using paired_word P Q ξ η []

lemma paired_entry (x : Letter d) :
    Related (paired P Q ξ η) (P.entry x) (Q.entry x) := by
  intro p hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨w, rfl⟩ := hp
    have he := paired_word P Q ξ η (x :: w)
    rw [word_cons, word_cons, ← mulVec_mulVec, ← mulVec_mulVec] at he
    exact he
  | zero =>
    simp only [Prod.fst_zero, Prod.snd_zero, mulVec_zero]
    exact (paired P Q ξ η).zero_mem
  | add p q _ _ hp hq =>
    simp only [Prod.fst_add, Prod.snd_add, mulVec_add]
    exact (paired P Q ξ η).add_mem hp hq
  | smul c p _ hp =>
    simp only [Prod.smul_fst, Prod.smul_snd, mulVec_smul]
    exact (paired P Q ξ η).smul_mem c hp

lemma paired_S : RelatesBlocks (paired P Q ξ η) P.S Q.S :=
  fun i j => paired_entry P Q ξ η ⟨.linear, i, j⟩

lemma paired_C : RelatesBlocks (paired P Q ξ η) P.C Q.C :=
  fun i j => paired_entry P Q ξ η ⟨.constant, i, j⟩

variable {P Q ξ η}

lemma paired_moment
    (hm : ∀ w, vectorState ξ (P.word w) = vectorState η (Q.word w))
    (p : (ι → ℂ) × (ι → ℂ)) (hp : p ∈ paired P Q ξ η) :
    star ξ ⬝ᵥ p.1 = star η ⬝ᵥ p.2 := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨w, rfl⟩ := hp
    exact hm w
  | zero => simp
  | add p q _ _ hp hq => simp only [Prod.fst_add, Prod.snd_add, dotProduct_add, hp, hq]
  | smul c p _ hp => simp only [Prod.smul_fst, Prod.smul_snd, dotProduct_smul, hp]

lemma paired_gram
    (hm : ∀ w, vectorState ξ (P.word w) = vectorState η (Q.word w))
    (had : ∀ x, Related (paired P Q ξ η) (P.entry x)ᴴ (Q.entry x)ᴴ) :
    EqualGram (paired P Q ξ η) := by
  intro p hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨w, rfl⟩ := hp
    induction w with
    | nil =>
      simp only [word_nil, one_mulVec]
      exact paired_moment hm
    | cons x w ih =>
      intro q hq
      change star (P.word (x :: w) *ᵥ ξ) ⬝ᵥ q.1 = star (Q.word (x :: w) *ᵥ η) ⬝ᵥ q.2
      rw [word_cons, word_cons, ← mulVec_mulVec, ← mulVec_mulVec, dot_mulVec_conj,
        dot_mulVec_conj (Q.entry x)]
      exact ih _ (had x q hq)
  | zero => simp
  | add p q _ _ hp hq =>
    intro r hr
    simp only [Prod.fst_add, Prod.snd_add, star_add, add_dotProduct, hp r hr, hq r hr]
  | smul c p _ hp =>
    intro r hr
    simp only [Prod.smul_fst, Prod.smul_snd, star_smul, smul_dotProduct, hp r hr]

theorem paired_unitary
    (hm : ∀ w, vectorState ξ (P.word w) = vectorState η (Q.word w))
    (had : ∀ x, Related (paired P Q ξ η) (P.entry x)ᴴ (Q.entry x)ᴴ)
    (hd : FullDomain (paired P Q ξ η)) :
    ∃ U : unitaryGroup ι ℂ, U.val *ᵥ ξ = η ∧
      Intertwines U.val P.S Q.S ∧ Intertwines U.val P.C Q.C := by
  obtain ⟨U, hu⟩ := graph_unitary (paired_gram hm had) hd
  exact ⟨U, hu _ (paired_vector P Q ξ η),
    fun i j => related_intertwines hd hu (paired_S P Q ξ η i j),
    fun i j => related_intertwines hd hu (paired_C P Q ξ η i j)⟩

end Pencil

end Kpz.Profile.Scatter
