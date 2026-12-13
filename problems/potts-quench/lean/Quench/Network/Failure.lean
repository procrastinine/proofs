module

public import Quench.Network.Possible
public import Quench.Network.Coin

/-!
# Probability of avoiding every wired interface in an independent completion
-/

@[expose] public section
noncomputable section

open Finset

namespace Quench.FK.Slices

open scoped Classical

variable {V E : Type*} {P : Model V E} {r s : Setoid V} {T F : Finset E}
    {a : V × V} {x u v : V} {e : E} {j : ℕ}

variable {S : Slices P} variable {B : Finset ℕ}

def failure (S : Slices P) (B : Finset ℕ) (F : Finset E) : ℝ :=
  if ∃ j ∈ B, S.possible j F then 0 else 1

theorem failure_nonneg (S : Slices P) (B : Finset ℕ) (F : Finset E) :
    0 ≤ S.failure B F := by unfold failure;split <;> simp

theorem failure_anti (S : Slices P) (B : Finset ℕ) : Antitone (S.failure B) := by
  intro F G h
  unfold failure
  split_ifs with hg hf hf
  · exact le_rfl
  · exact zero_le_one
  · obtain ⟨j,hj,hp⟩ := hf
    exact (hg ⟨j,hj,S.possible_mono j h hp⟩).elim
  exact le_rfl

variable [DecidableEq E]

def survival (S : Slices P) (B : Finset ℕ) (F T : Finset E) :=
  P.coins.mean ⊥ T (fun ω => S.failure B (F ∪ ω))

theorem survival_nonneg (S : Slices P) (B : Finset ℕ) (F T : Finset E) :
    0 ≤ S.survival B F T :=
  P.coins.mean_nonneg _ _ fun _ _ => S.failure_nonneg _ _

theorem survival_one (h : ¬∃ j ∈ B, S.possible j (F ∪ T)) :
    S.survival B F T = 1 := by
  refine (P.coins.mean_congr ⊥ T (g := fun _ => (1:ℝ)) ?_).trans (P.coins.mean_const _ _ _)
  intro ω hω
  rw [failure,ite_eq_right]
  rintro ⟨j,hj,hp⟩
  exact h ⟨j,hj,S.possible_mono _ (union_subset_union le_rfl hω) hp⟩

theorem survival_open (S : Slices P) (B : Finset ℕ) (F T : Finset E) (e : E) :
    S.survival B (insert e F) T ≤ S.survival B F T :=
  P.coins.mean_mono _ _ fun _ _ =>
    S.failure_anti B (union_subset_union (subset_insert _ _) le_rfl)

variable [Finite V]

theorem survival_step (S : Slices P) (B : Finset ℕ) (F : Finset E)
    (h : e ∉ T) : S.survival B F (insert e T) =
      (1-P.coin e)*S.survival B F T + P.coin e*S.survival B (insert e F) T := by
  rw [survival,P.coins_insert h]
  simp only [survival,insert_union,union_insert]

end Quench.FK.Slices
end
