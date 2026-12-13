module

public import Quench.Network.Barrier
public import Quench.Network.Failure
public import Quench.Network.Branches

/-!
# Depth-ordered exploration and strict loss of boundary influence

The independent completion couples only to the lower record. All
cuts still possible in a completion lie beyond the revealed edges.
This invariant allows the next step to use a single, earliest
incident edge, even if the exploration returns to an earlier row.
-/

@[expose] public section
noncomputable section

open Finset

namespace Quench.FK.Slices

open scoped Classical

variable {V E : Type*} {P : Model V E} {r s : Setoid V} {T F : Finset E}
    {a : V × V} {x u v : V} {e : E} {j : ℕ}

variable {S : Slices P} [Finite V] [DecidableEq E]

variable {B : Finset ℕ}

omit [Finite V] [DecidableEq E] in
theorem earliest (h : ∃ e ∈ T, Touch x s (P.ends e)) (S : Slices P) :
    ∃ e ∈ T, Touch x s (P.ends e) ∧ ∀ b ∈ T, S.step b < S.step e → ¬Touch x s (P.ends b) := by
  obtain ⟨e,he,ht⟩ := h
  let U := T.filter fun b => Touch x s (P.ends b)
  obtain ⟨b,hb,hm⟩ := exists_min_image U S.step ⟨e,mem_filter.mpr ⟨he,ht⟩⟩
  obtain ⟨h₀,h₁⟩ := mem_filter.mp hb
  exact ⟨b,h₀,h₁,fun c hc hl ht' => hl.not_ge (hm c (mem_filter.mpr ⟨hc,ht'⟩))⟩

theorem explore (hx : ∀ j ∈ B, S.row x < j)
    (hu : ∀ j ∈ B, j ≤ S.row a.1) (hv : ∀ j ∈ B, j ≤ S.row a.2)
    (h : Rooted x r s) (hf : links P.ends F ≤ r) (hd : S.ready B F T s) :
    P.prob s T a - P.prob r T a ≤ S.survival B F T * P.prob s T (a.1,x) := by
  induction T using Finset.strongInductionOn generalizing F r s with
  | _ T ih =>
    by_cases heq : P.prob s T a = P.prob r T a
    · rw [heq,sub_self]
      exact mul_nonneg (survival_nonneg _ _ _ _) (P.prob_mem _ _ _).1
    have free (j : ℕ) (hj : j ∈ B) (hp : S.possible j (F ∪ T))
        (ht : ∀ b ∈ T, S.step b < j → ¬Touch x s (P.ends b)) :
        ¬∃ z, S.row z = j ∧ s z x := by
      rintro ⟨z,hz,hzx⟩
      have hb := detected h.le hf hz hzx ht hp
      exact heq (barrier (hd j hj hp) hb h.le T (hu j hj) (hv j hj))
    by_cases ht : ∀ e ∈ T, ¬Touch x s (P.ends e)
    · have ha : s a.1 x := by
        by_contra hn
        exact heq (P.explored h ht a hn)
      have h₀ : ¬∃ j ∈ B, S.possible j (F ∪ T) := by
        rintro ⟨j,hj,hp⟩
        exact free j hj hp (fun e he _ => ht e he)
          ⟨_,le_antisymm ((hd j hj hp).upper (hx j hj).le (s.symm' ha)) (hu j hj),ha⟩
      rw [survival_one h₀,one_mul]
      exact P.explore h T a
    push Not at ht
    obtain ⟨e,he,ht,hm⟩ := earliest ht S
    have hl : ∀ j ∈ B, S.possible j (F ∪ T) → S.step e < j := by
      intro j hj hp
      by_contra! hn
      exact free j hj hp (fun b hb h' => hm b hb (h'.trans_le hn))
        ((hd j hj hp).interface (hx j hj) hn ht)
    let U := T.erase e
    have hi : U ⊂ T := erase_ssubset he
    have hk : e ∉ U := notMem_erase _ _
    have h₁ : F ∪ U ⊆ F ∪ T := union_subset_union le_rfl hi.1
    have h₂ : insert e F ∪ U ⊆ F ∪ T := by
      rw [insert_union]
      exact insert_subset (mem_union_right _ he) h₁
    have h₃ : links P.ends (insert e F) ≤ r ⊔ wire (P.ends e) := by
      rw [links_insert,sup_comm]
      exact sup_le_sup_right hf _
    have h₀ := ih U hi h hf (hd.restrict h₁)
    have h₄ := ih U hi (h.enlarge ht) hf (hd.opened h₁ hl)
    have h₅ := ih U hi (h.both _) h₃ (hd.opened h₂ hl)
    rw [← insert_erase he,survival_step _ _ _ hk]
    exact reveal_step hk h.le (S.survival_open _ _ _ _) h₀ h₄ h₅

end Quench.FK.Slices
end
