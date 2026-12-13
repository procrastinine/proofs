import Gacs.CrossTorus
import Gacs.ActiveCost

/-!
# Incidence bounds for full crosses

Even the simultaneous difference of many crosses is read at rate at
least the side of the torus. A clock can see at most six crosses.
-/

open Finset

noncomputable section

namespace Gacs.Readout.Square

variable {m : ℕ} [NeZero m]

theorem arms_bound (i : ZMod m) : (arms i).card ≤ 2*m := by
  let r : ZMod m → Cell m := fun y => (i,y)
  let c : ZMod m → Cell m := fun x => (x,-i)
  have he : arms i ⊆ univ.image r ∪ univ.image c := by
    rintro ⟨x,y⟩ h
    rcases (mem_arms _ _).mp h with h|h
    · exact mem_union_left _ (mem_image.mpr ⟨y,mem_univ _,Prod.ext h.symm rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨x,mem_univ _,Prod.ext rfl h.symm⟩)
  apply (card_le_card he).trans
  apply (card_union_le ..).trans
  exact (Nat.add_le_add card_image_le card_image_le).trans_eq (by simp [ZMod.card,two_mul])

theorem visibility (x : Cell m) : ((spins m).model.visible x).card ≤ 6 := by
  let pair := fun y : Cell m => ({y.1,-y.2} : Finset (ZMod m))
  have hp (y) : (pair y).card ≤ 2 := by
    apply (card_insert_le ..).trans
    simp
  have h (i : ZMod m) (y : Cell m) (hi : i ∉ pair y) : y ∉ arms i := by
    rw [mem_arms]
    simp only [pair,mem_insert,mem_singleton] at hi
    intro he
    exact hi (he.imp Eq.symm (fun hy => by simp [hy]))
  have he : (spins m).model.visible x ⊆ (pair x ∪ pair (north x)) ∪ pair (east x) := by
    intro i hi
    have hk := (mem_filter.mp hi).2
    by_contra hn
    apply hk
    rw [Spins.kept]
    intro y hy
    have hy' : y=x ∨ y=north x ∨ y=east x := by simpa [spins] using hy
    have hi' : i ∉ pair y := by
      simp only [mem_union] at hn
      rcases hy' with rfl|rfl|rfl <;> tauto
    exact (Spins.mask_singleton _ _ _).trans (decide_eq_false (h _ _ hi'))
  apply (card_le_card he).trans
  apply (card_union_le ..).trans
  exact Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add (hp _) (hp _))) (hp _)

theorem all_loss (A : Finset (ZMod m)) (ha : A ≠ ∅) : (m:ℝ) ≤ (spins m).model.loss A := by
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr ha
  let f : ZMod m → Cell m := fun j => (if j ∈ A then j else i,-j)
  have hf : Function.Injective f := by
    intro a b h
    exact neg_injective (congrArg Prod.snd h)
  have hx (j : ZMod m) : (spins m).mask A (f j) = true := by
    by_cases hj : j ∈ A
    · have he : f j = (spins m).site j := by simp [f,spins,hj]
      rw [he,Spins.mask_private,decide_eq_true hj]
    · have he : A.filter (fun z => f j ∈ (spins m).arms z) = {i} := by
        ext z
        simp only [mem_filter,mem_singleton,spins,mem_arms,f,ite_eq_right hj,neg_inj]
        grind
      rw [Spins.mask,he]
      simp
  have hu : univ.image f ⊆ univ \ (spins m).model.keep A := by
    intro x h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    refine mem_sdiff.mpr ⟨mem_univ _,fun h => ?_⟩
    have ht := ((spins m).kept _ _).mp h _ ((spins m).center _)
    rw [hx] at ht
    contradiction
  have hc := card_le_card hu
  rw [card_image_of_injective _ hf,card_univ,ZMod.card] at hc
  rw [Spins.lost]
  exact_mod_cast hc

end Gacs.Readout.Square
