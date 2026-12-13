module

public import Quench.Network.Slices

/-!
# An earliest eligible edge detects every possible earlier barrier
-/

@[expose] public section
noncomputable section

open Finset

namespace Quench.FK.Slices

open scoped Classical

variable {V E : Type*} {P : Model V E} {r s : Setoid V} {T F : Finset E}
    {a : V × V} {x u v : V} {e : E} {j : ℕ}

variable {S : Slices P} [DecidableEq E]

/-- Complete the lower record on the side up to j. -/
def possible (S : Slices P) (j : ℕ) (F : Finset E) :=
  S.Full j (links P.ends (F.filter fun e => S.step e < j))

omit [DecidableEq E] in
theorem possible_mono (S : Slices P) (j : ℕ) : Monotone (S.possible j) :=
  fun _ _ h hh => Full.mono hh (links_mono _ (filter_subset_filter _ h))

/-- Edges away from an upper component cannot enlarge a lower component
which already meets it. -/
theorem away (h : r ≤ s) (hu : s u x) (ht : ∀ e ∈ T, ¬Touch x s (P.ends e))
    (hv : (r ⊔ links P.ends T) u v) : r u v := by
  induction T using Finset.induction_on generalizing v with
  | empty => rwa [links_empty,sup_bot_eq] at hv
  | @insert e T he ih =>
    have h₀ {v} := ih (v := v) (fun b hb => ht b (mem_insert_of_mem hb))
    have h₁ := ht e (mem_insert_self _ _)
    rw [links_insert,← sup_assoc,sup_right_comm r,after_wire (r ⊔ links P.ends T) (P.ends e) (u,v)] at hv
    rcases hv with hv|⟨h₂,_⟩|⟨h₂,_⟩
    · exact h₀ hv
    · exact (h₁ (.inl (s.trans' (s.symm' (h (h₀ h₂))) hu))).elim
    exact (h₁ (.inr (s.trans' (s.symm' (h (h₀ h₂))) hu))).elim

theorem detected (hr : r ≤ s) (hf : links P.ends F ≤ r)
    (hu : S.row u = j) (hx : s u x)
    (ht : ∀ e ∈ T, S.step e < j → ¬Touch x s (P.ends e))
    (hp : S.possible j (F ∪ T)) : S.Full j r := by
  let U := T.filter fun e => S.step e < j
  have hh : links P.ends ((F ∪ T).filter fun e => S.step e < j) ≤ r ⊔ links P.ends U := by
    rw [filter_union,links_union]
    exact sup_le_sup ((links_mono _ (filter_subset _ _)).trans hf) le_rfl
  have he (v) (hv : S.row v = j) : r u v := by
    exact away (P := P) (T := U) hr hx (fun e h =>
      ht e (mem_filter.mp h).1 (mem_filter.mp h).2) (hh (hp hu hv))
  exact fun _ _ h₁ h₂ => r.trans' (r.symm' (he _ h₁)) (he _ h₂)

def ready (S : Slices P) (B : Finset ℕ) (F T : Finset E) (s : Setoid V) :=
  ∀ j ∈ B, S.possible j (F ∪ T) → S.Left j s

theorem ready.restrict {B : Finset ℕ} {U R : Finset E}
    (h : S.ready B F T s) (hu : R ∪ U ⊆ F ∪ T) :
    S.ready B R U s := fun j hj hp => h j hj (S.possible_mono j hu hp)

theorem ready.opened {B : Finset ℕ} {U R : Finset E}
    (h : S.ready B F T s) (hu : R ∪ U ⊆ F ∪ T)
    (ha : ∀ j ∈ B, S.possible j (F ∪ T) → S.step e < j) :
    S.ready B R U (s ⊔ wire (P.ends e)) := by
  intro j hj hp
  have hh := S.possible_mono j hu hp
  exact (h j hj hh).step (ha j hj hh)

end Quench.FK.Slices
end
