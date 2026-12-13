module

public import Quench.Network.Independent
public import Quench.Network.Neutral

/-!
# A disjoint family of events that each wire an intermediate row
-/

@[expose] public section
noncomputable section

open Finset

namespace Quench.FK.Slices

open scoped Classical

variable {V E : Type*} {P : Model V E} {r s : Setoid V} {T F : Finset E}
    {a : V × V} {x u v : V} {e : E} {j : ℕ}

variable [DecidableEq E]

variable {S : Slices P} {B : Finset ℕ}

theorem survival_le {I : Type*} (U : I → Finset E) (f : I → Finset E → ℝ) (A : Finset I)
    (ht : ∀ i ∈ A, U i ⊆ T) (hd : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (U i) (U j))
    (hf : ∀ i ∈ A, ∀ ω, f i ω ≤ 1)
    (hw : ∀ i ∈ A, ∀ ω ⊆ U i, f i ω ≠ 0 → ∃ j ∈ B, S.possible j ω) :
    S.survival B ∅ T ≤ ∏ i ∈ A, (1-P.coins.mean ⊥ (U i) (f i)) := by
  have hp := P.coins_blocks U (fun i ω => 1 - f i ω) A ht hd
  simp only [Model.mean_sub,Model.mean_const] at hp
  rw [← hp]
  refine P.coins.mean_mono _ _ fun ω _ => ?_
  rw [empty_union,failure]
  split
  · exact prod_nonneg fun i hi => sub_nonneg.mpr (hf i hi _)
  rename_i hn
  refine le_of_eq (prod_eq_one fun i hi => sub_eq_self.mpr ?_).symm
  by_contra hh
  obtain ⟨j,hj,hp⟩ := hw i hi _ inter_subset_right hh
  exact hn ⟨j,hj,S.possible_mono j inter_subset_left hp⟩


variable {C I J : Type*} [Fintype I] [Fintype J]
    [Fintype V] [DecidableEq V] [Fintype C] [AddCommGroup C] [DecidableEq C]
    {X : I → V} {Y : J → V} {f : (I → C) → ℝ} {g : (J → C) → ℝ}
    {A D δ : ℝ}

/-- A bound with the single-cluster connection probability and the
additional cost of maintaining two independent colours. A good event
need only wire its right row using edges up to that row. -/
theorem strict_block (h : ∀ i k, S.Across B (X i) (Y k))
    (hc : P.q = Potts.q C) (hq : 2 ≤ P.q)
    (hi : ∀ a b, f (fun i => a i + b) = f a) (ha : 0 ≤ A) (hd : 0 ≤ D)
    (hf : ∀ c, |f c| ≤ A) (hg : ∀ c, |g c| ≤ D)
    {L : Type*} (U : L → Finset E) (good : L → Finset E → ℝ) (H : Finset L)
    (ht : ∀ i ∈ H, U i ⊆ T) (hj : ∀ i ∈ H, ∀ j ∈ H, i ≠ j → Disjoint (U i) (U j))
    (hb : ∀ i ∈ H, ∀ ω, good i ω ≤ 1)
    (hw : ∀ i ∈ H, ∀ ω ⊆ U i, good i ω ≠ 0 → ∃ j ∈ B, S.possible j ω)
    (hp : ∀ i ∈ H, δ ≤ P.coins.mean ⊥ (U i) (good i)) :
    |P.spinCov ⊥ T (fun c => f (c ∘ X)) (fun c => g (c ∘ Y))| ≤
      (2 + 2 * (Fintype.card I : ℝ) * Fintype.card J) * A * D * (1-δ)^H.card *
        ∑ i, ∑ k, P.prob ⊥ T (X i,Y k) := by
  refine (neutral_mixing h hc hq hi ha hd hf hg).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) ?_
  · refine (survival_le U good H ht hj hb hw).trans ?_
    rw [← prod_const]
    refine prod_le_prod₀ (fun i hi => sub_nonneg.mpr ?_) fun i hi =>
      sub_le_sub_left (hp i hi) _
    exact (P.coins.mean_mono _ _ (g := fun _ => (1:ℝ)) fun ω _ => hb i hi ω).trans_eq
      (P.coins.mean_const _ _ _)
  exact sum_nonneg fun i _ => sum_nonneg fun k _ => (P.prob_mem _ _ _).1
end Quench.FK.Slices
end
