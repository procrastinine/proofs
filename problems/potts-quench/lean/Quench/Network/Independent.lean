module

public import Quench.Network.Coin
public import Quench.FK.Cut

/-!
# Disjoint events in the independent completion
-/

@[expose] public section
noncomputable section

open Finset

namespace Quench.FK.Model

open scoped Classical

variable {V E : Type*} {P : Model V E} {r s : Setoid V} {T F : Finset E}
    {a : V × V} {x u v : V} {e : E} {j : ℕ}

variable [DecidableEq E]

theorem coins_block (P : Model V E) (h : F ⊆ T) (f g : Finset E → ℝ)
    (ho : ∀ ω ⊆ T, g (ω ∩ (T \ F)) = g ω) :
    P.coins.mean ⊥ T (fun ω => f (ω ∩ F) * g ω) =
      P.coins.mean ⊥ F f * P.coins.mean ⊥ T g := by
  have hd : Disjoint F (T \ F) := disjoint_sdiff
  have hc := P.coins.conditional ⊥ hd (fun ω => f (ω ∩ F) * g ω)
  rw [union_sdiff_of_subset h] at hc
  rw [hc,← mean_mul]
  refine P.coins.mean_congr _ _ fun ω hω => ?_
  rw [coins_mean,← mean_mul_right]
  refine P.coins.mean_congr _ _ fun ξ hξ => ?_
  rw [recover_inside hd hξ inter_subset_right]
  have hu : ξ ∪ ω ∩ (T \ F) ⊆ T := union_subset (hξ.trans h) (inter_subset_left.trans hω)
  rw [← ho _ hu,recover_outside hd hξ inter_subset_right,ho _ hω]

theorem coins_blocks (P : Model V E) {I : Type*} (U : I → Finset E)
    (f : I → Finset E → ℝ) (B : Finset I) (ht : ∀ i ∈ B, U i ⊆ T)
    (hd : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → Disjoint (U i) (U j)) :
    P.coins.mean ⊥ T (fun ω => ∏ i ∈ B, f i (ω ∩ U i)) =
      ∏ i ∈ B, P.coins.mean ⊥ (U i) (f i) := by
  induction B using Finset.induction_on with
  | empty => simp [mean_const]
  | @insert i B hi ih =>
    have hh := subset_insert i B
    have hj := mem_insert_self i B
    simp only [prod_insert hi]
    rw [coins_block P (ht i hj) (f i) (fun ω => ∏ j ∈ B, f j (ω ∩ U j)),
      ih (fun j hj => ht j (hh hj)) (fun j hj k hk => hd j (hh hj) k (hh hk))]
    intro ω hω
    refine prod_congr rfl fun j hj' => congrArg (f j) ?_
    have h₀ := disjoint_left.mp (hd i hj j (hh hj') (ne_of_mem_of_not_mem hj' hi).symm)
    ext e
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hω h.1,fun he => h₀ he h.2⟩,h.2⟩⟩

variable [Finite V]

theorem all_on (P : Model V E) (T : Finset E) :
    P.coins.mean ⊥ T (fun ω => if T ⊆ ω then 1 else 0) = ∏ e ∈ T, P.coin e := by
  induction T using Finset.induction_on with
  | empty => simp [mean_const]
  | @insert e T he ih =>
    rw [P.coins_insert he,prod_insert he]
    have h₀ : P.coins.mean ⊥ T (fun ω => if insert e T ⊆ ω then (1:ℝ) else 0) = 0 := by
      refine (P.coins.mean_congr _ _ (g := fun _ => (0:ℝ)) ?_).trans (P.coins.mean_const _ _ _)
      intro ω hω
      simp [show ¬insert e T ⊆ ω from fun h => he (hω (h (mem_insert_self _ _)))]
    rw [h₀,mul_zero,zero_add,← ih]
    refine congrArg (P.coin e * ·) (P.coins.mean_congr _ _ fun ω _ => ?_)
    simp only [insert_subset_iff,mem_insert_self,true_and]
    simp only [show T ⊆ insert e ω ↔ T ⊆ ω from
      ⟨fun h _ hx => (mem_insert.mp (h hx)).resolve_left (ne_of_mem_of_not_mem hx he),
        fun h => h.trans (subset_insert _ _)⟩]

theorem all_off (P : Model V E) (T : Finset E) :
    P.coins.mean ⊥ T (fun ω => if ω = ∅ then 1 else 0) = ∏ e ∈ T, (1-P.coin e) := by
  induction T using Finset.induction_on with
  | empty => simp [mean_empty]
  | @insert e T he ih =>
    rw [P.coins_insert he,prod_insert he,ih]
    simp [mean_const]

theorem some_on (P : Model V E) (T : Finset E) :
    P.coins.mean ⊥ T (fun ω => if ω.Nonempty then 1 else 0) =
      1 - ∏ e ∈ T, (1-P.coin e) := by
  rw [← all_off,← P.coins.mean_const ⊥ T 1,← mean_sub]
  refine P.coins.mean_congr _ _ fun ω _ => ?_
  simp only [mean_const]
  by_cases h : ω.Nonempty
  · simp [h,h.ne_empty]
  simp [not_nonempty_iff_eq_empty.mp h]

end Quench.FK.Model
end
