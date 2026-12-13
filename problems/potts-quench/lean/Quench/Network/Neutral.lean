module

public import Quench.Network.Through
public import Quench.Network.Shared
public import Quench.FK.Mixing

/-!
# A neutral observable at the first boundary suppresses single-colour transmission
-/

@[expose] public section
noncomputable section

open Finset

namespace Quench.FK.Slices

open scoped Classical

variable {V E : Type*} {P : Model V E} {r s : Setoid V} {T F : Finset E}
    {a : V × V} {x u v : V} {e : E} {j : ℕ}

variable {C I J : Type*} {S : Slices P} {B : Finset ℕ} [Fintype I] [Fintype J]
  [Fintype V] [DecidableEq V] [Fintype C] [AddCommGroup C]
  {X : I → V} {Y : J → V} {f : (I → C) → ℝ} {g : (J → C) → ℝ}
  {A D : ℝ}

theorem single_cluster (h : ∀ i k, S.Across B (X i) (Y k)) (ω : Finset E)
    (hp : ∃ j ∈ B, S.possible j ω)
    (hi : ∀ a b, f (fun i => a i + b) = f a) :
    colourMean (links P.ends ω) (fun c => f (c ∘ X) * g (c ∘ Y)) =
      colourMean ((links P.ends ω).comap X) f * colourMean ((links P.ends ω).comap Y) g := by
  by_cases hh : ∀ i k, ¬links P.ends ω (X i) (Y k)
  · exact colour_independent _ _ _ _ _ hh
  push Not at hh
  obtain ⟨i,k,hk⟩ := hh
  obtain ⟨j,hj,hp⟩ := hp
  obtain ⟨hx,hy⟩ := h i k j hj
  obtain ⟨p,he,_⟩ := crossing hx hy hk
  exact Shared.colours _ _ _ (p := p) (fun a b hab =>
    shared_component hp (h a b _ hj).1 (h a b _ hj).2 he hab) hi

theorem conditional (h : ∀ i k, S.Across B (X i) (Y k))
    (hi : ∀ a b, f (fun i => a i + b) = f a) (ha : 0 ≤ A) (hd : 0 ≤ D)
    (hf : ∀ c, |f c| ≤ A) (hg : ∀ c, |g c| ≤ D) (ω : Finset E) :
    |colourMean (⊥ ⊔ links P.ends ω) (fun c => f (c ∘ X) * g (c ∘ Y)) -
      P.onBlock ⊥ X f ω * P.onBlock ⊥ Y g ω| ≤
        2 * A * D * (S.failure B ω * P.reach ⊥ X Y ω) := by
  unfold failure
  split
  · rename_i hp
    rw [zero_mul,mul_zero,Model.onBlock,Model.onBlock,bot_sup_eq,single_cluster h ω hp hi,
      sub_self,abs_zero]
  rw [one_mul]
  exact P.colour_cov _ _ _ ha hd hf hg _

variable [DecidableEq E]

omit [DecidableEq V] in
theorem suppress (S : Slices P) (B : Finset ℕ) (T : Finset E) (X : I → V) (Y : J → V) :
    P.mean ⊥ T (fun ω => S.failure B ω * P.reach ⊥ X Y ω) ≤
      S.survival B ∅ T * P.mean ⊥ T (P.reach ⊥ X Y) := by
  have hh := P.association T ⊥ (f := fun ω => (-1)*S.failure B ω)
    (fun _ _ h => by simpa using (S.failure_anti B h)) (P.reach_mono ⊥ X Y)
  simp only [mul_assoc] at hh
  rw [Model.mean_mul,Model.mean_mul] at hh
  have h₀ := P.coins_dominate ⊥ T (S.failure_anti B)
  simp only [survival,empty_union]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₀
    (P.mean_nonneg _ _ fun _ _ => P.reach_nonneg _ _ _ _))
  linarith

variable [DecidableEq C]

/-- This holds for every ordered choice of cuts in a finite layered
graph, including nonuniform couplings, repeated indices and loops.
Only the observable on the first list has to be invariant. -/
theorem neutral_mixing (h : ∀ i k, S.Across B (X i) (Y k))
    (hc : P.q = Potts.q C) (hq : 2 ≤ P.q)
    (hi : ∀ a b, f (fun i => a i + b) = f a) (ha : 0 ≤ A) (hd : 0 ≤ D)
    (hf : ∀ c, |f c| ≤ A) (hg : ∀ c, |g c| ≤ D) :
    |P.spinCov ⊥ T (fun c => f (c ∘ X)) (fun c => g (c ∘ Y))| ≤
      (2 + 2 * (Fintype.card I : ℝ) * Fintype.card J) * A * D * S.survival B ∅ T *
        ∑ i, ∑ k, P.prob ⊥ T (X i,Y k) := by
  have h₁ := P.abs_mean ⊥ T (conditional h hi ha hd hf hg)
  rw [Model.mean_sub,Model.mean_mul] at h₁
  have h₂ := P.cov_comparison ⊥ T (P.block_change ⊥ X ha hf) (P.block_change ⊥ Y hd hg)
  rw [P.cov_scaled] at h₂
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left (cov_reach hq X Y h) (mul_nonneg ha hd))
  have h₄ := h₁.trans (mul_le_mul_of_nonneg_left (suppress S B T X Y) (by positivity))
  rw [Model.spinCov,P.edwards_sokal ⊥ T hc,P.spin_block ⊥ T X hc,P.spin_block ⊥ T Y hc,
    ← P.mean_reach ⊥ T X Y]
  rw [Model.cov] at h₃
  exact (abs_sub_le _ _ _).trans ((add_le_add h₄ h₃).trans_eq (by ring))

end Quench.FK.Slices
end
