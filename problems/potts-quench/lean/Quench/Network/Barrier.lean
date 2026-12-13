module

public import Quench.Network.Slices

/-!
# Screening of connectivity after an entire interface is wired
-/

@[expose] public section
noncomputable section

open Finset

namespace Quench.FK.Slices

open scoped Classical

variable {V E : Type*} {P : Model V E} {r s : Setoid V} {T F : Finset E}
    {a : V × V} {x u v : V} {e : E} {j : ℕ}

variable {S : Slices P} [Finite V] [DecidableEq E]

/-- Connectivity probabilities depend on the restriction of the boundary
condition to the vertices that can still be used. -/
theorem right_only (S : Slices P)
    (h : ∀ ⦃u v⦄, j ≤ S.row u → j ≤ S.row v → (s u v ↔ r u v))
    (ht : ∀ e ∈ T, j ≤ S.step e) (hu : j ≤ S.row a.1) (hv : j ≤ S.row a.2) :
    P.prob s T a = P.prob r T a := by
  induction T using Finset.induction_on generalizing r s a with
  | empty =>
    rw [Model.prob,Model.prob,Model.mean_empty,Model.mean_empty,Model.connect,Model.connect,
      links_empty,sup_bot_eq,sup_bot_eq]
    simp only [linked,h hu hv]
  | @insert e T he ih =>
    have hs := ht e (mem_insert_self _ _)
    have hx := hs.trans (S.first e).1
    have hy := hs.trans (S.last e).1
    have hT : ∀ f ∈ T, j ≤ S.step f := fun f hf => ht f (mem_insert_of_mem hf)
    have hc : P.chance s T e = P.chance r T e := by
      rw [Model.chance,Model.chance,Model.factor,Model.factor,ih h hT hx hy]
    rw [P.prob_insert he,P.prob_insert he,hc,ih h hT hu hv,
      ih (r := r ⊔ wire (P.ends e)) (s := s ⊔ wire (P.ends e)) _ hT hu hv]
    intro x y h₁ h₂
    rw [after_wire s _ (x,y),after_wire r _ (x,y),h h₁ h₂,h h₁ hx,h h₂ hy,h h₁ hy,h h₂ hx]

/-- Revealing an edge on the left in either order leaves the right
marginal unchanged when the interface has already merged. -/
theorem barrier (hs : S.Left j s) (hf : S.Full j r) (hr : r ≤ s)
    (T : Finset E) (hu : j ≤ S.row a.1) (hv : j ≤ S.row a.2) :
    P.prob s T a = P.prob r T a := by
  induction T using Finset.strongInductionOn generalizing r s with
  | _ T ih =>
    by_cases ht : ∀ e ∈ T, j ≤ S.step e
    · exact right_only S (fun _ _ => hs.eq_on_right hf hr) ht hu hv
    push Not at ht
    obtain ⟨e,he,ht⟩ := ht
    let U := T.erase e
    have hi : U ⊂ T := erase_ssubset he
    have hl := hs.step ht
    have h₀ := ih U hi hs hf hr
    have h₁ := ih U hi hl hf (hr.trans le_sup_left)
    have h₂ := ih U hi hl (hf.mono (show r ≤ r ⊔ wire (P.ends e) from le_sup_left))
      (sup_le_sup_right hr _)
    have hne : e ∉ U := notMem_erase _ _
    rw [← insert_erase he,P.prob_insert hne,P.prob_insert hne,h₀,← h₂,h₁]
    ring

end Quench.FK.Slices
end
