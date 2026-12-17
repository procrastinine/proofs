import Kpz.ThermalState.FusionWord

/-!
# A nonvanishing coefficient from the raising equations
-/

noncomputable section

open Kpz.Lax Matrix
open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


variable {y : Cfg d n} {ψ : Cfg d n → ℂ}

lemma replace_swap (w : Cfg d n) {p q : Fin n} {b : Fin d}
    (he : q ≠ p → w q = b) :
    Function.update (Function.update w p b) q (w p) = w ∘ Equiv.swap p q := by
  by_cases hp : q = p
  · subst q
    simp
  funext j
  by_cases hj : j = p
  · subst j
    simp [Function.update_of_ne (Ne.symm hp),he hp]
  by_cases hq : j = q
  · subst j
    simp
  simp [Function.update_of_ne hj,Function.update_of_ne hq,
    Equiv.swap_apply_of_ne_of_ne hj hq]

/-- Raising equations together with the order of the first
disagreement suffice. No diagonal weight formula is needed. -/
structure RaisesFrom (y : Cfg d n) (ψ : Cfg d n → ℂ) : Prop where
  kill : ∀ a b, a < b → Gfull d n a b *ᵥ ψ = 0
  rows : ∀ p q, y p = y q → ∀ w : Cfg d n, ψ (w ∘ Equiv.swap p q) = ψ w
  first : ∀ {w}, ψ w ≠ 0 → ∀ p, (∀ j < p, w j = y j) → w p ≠ y p → y p < w p

lemma RaisesFrom.advance (h : RaisesFrom y ψ) {w : Cfg d n} (hw : ψ w ≠ 0)
    (p : Fin n) (ht : ∀ j < p, w j = y j) :
    ∃ v, ψ v ≠ 0 ∧ ∀ j ≤ p, v j = y j := by
  by_cases hp : w p = y p
  · exact ⟨w,hw,fun j hj => (lt_or_eq_of_le hj).elim (ht j) (fun e => e.symm ▸ hp)⟩
  have hu : y p < w p := h.first hw p ht hp
  let v := Function.update w p (y p)
  let S := fibre v (y p)
  have hsum : ∑ j ∈ S, ψ (Function.update v j (w p)) = 0 :=
    (matrix_unit _ _ _ _).symm.trans (congrFun (h.kill _ _ hu) v)
  have he : ∃ j ∈ S, p < j ∧ ψ (Function.update v j (w p)) ≠ 0 := by
    by_contra! hf
    have hzero : (∑ j ∈ S, ψ (Function.update v j (w p))) =
        ∑ j ∈ S, if j ≤ p then ψ w else 0 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      split
      next hle =>
        have he (hne : j ≠ p) : w j = y p := by
          have eq : v j = y p := mem_fibre.mp hj
          rwa [show v j = w j from Function.update_of_ne hne _ _] at eq
        have hy : y p = y j := by
          rcases hle.eq_or_lt with rfl|hj'
          · rfl
          · exact (he hj'.ne).symm.trans (ht _ hj')
        exact (congrArg ψ (replace_swap _ he)).trans (h.rows p j hy w)
      next hgt => exact hf j hj (lt_of_not_ge hgt)
    have hpos : (S.filter fun j => j ≤ p).Nonempty :=
      ⟨p,Finset.mem_filter.mpr ⟨mem_fibre.mpr (Function.update_self _ _ _),le_rfl⟩⟩
    rw [hzero,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at hsum
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hpos).ne') hw hsum
  obtain ⟨j,_,hj,hj'⟩ := he
  refine ⟨_,hj',fun k hk => ?_⟩
  rw [Function.update_of_ne (hk.trans_lt hj).ne]
  rcases hk.eq_or_lt with rfl|hk
  · exact Function.update_self _ _ _
  · exact (Function.update_of_ne hk.ne _ _).trans (ht k hk)

lemma RaisesFrom.sorted_nonzero (h : RaisesFrom y ψ) (hn : ψ ≠ 0) : ψ y ≠ 0 := by
  have hx (k : ℕ) : ∃ w, ψ w ≠ 0 ∧ ∀ j : Fin n, j.val < k → w j = y j := by
    induction k with
    | zero =>
      obtain ⟨w,hw⟩ := Function.ne_iff.mp hn
      exact ⟨w,hw,fun _ hj => by omega⟩
    | succ k ih =>
      obtain ⟨w,hw,ht⟩ := ih
      by_cases hk : k < n
      · obtain ⟨v,hv,hv'⟩ := h.advance hw ⟨k,hk⟩ ht
        exact ⟨v,hv,fun j hj => hv' j (Nat.le_of_lt_succ hj)⟩
      · exact ⟨w,hw,fun j _ => ht j (by omega)⟩
  obtain ⟨w,hw,he⟩ := hx n
  exact (show w = y by funext j; exact he j j.isLt) ▸ hw

lemma SlotHighest.raises (h : SlotHighest y ψ) : RaisesFrom y ψ := by
  refine ⟨h.kill,h.rows,?_⟩
  intro w hw p ht hp
  obtain ⟨j,hj,hj'⟩ := h.disagree hw p hp
  exact lt_of_le_of_ne ((h.sorted (le_of_not_gt (fun he => hj' (ht _ he)))).trans_eq hj) hp.symm

lemma SlotHighest.advance (h : SlotHighest y ψ) {w : Cfg d n} (hw : ψ w ≠ 0)
    (p : Fin n) (ht : ∀ j < p, w j = y j) :
    ∃ v, ψ v ≠ 0 ∧ ∀ j ≤ p, v j = y j :=
  h.raises.advance hw p ht

lemma SlotHighest.sorted_nonzero (h : SlotHighest y ψ) : ψ y ≠ 0 :=
  h.raises.sorted_nonzero h.nonzero

end Kpz.ThermalState.Fusion
