module

public import Quench.FK.Colour

/-!
# The colours of two marked blocks

A block of vertices sees only the induced component partition. If the
two blocks are disjoint as sets of components, their colours are
independent. Both facts follow by restricting independent uniform
colours to an injection of quotient spaces.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK

open Potts

variable {X Y C : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype C] [Nonempty C]

def iid (f : (X → C) → ℝ) : ℝ := (∑ a, f a) / q C ^ Fintype.card X

theorem iid_one (X C : Type*) [Fintype X] [DecidableEq X] [Fintype C] [Nonempty C] :
    iid (fun _ : X → C => 1) = 1 := by
  simp [iid, q, Fintype.card_ne_zero]

omit [Nonempty C] in
theorem iid_joint (f : (X → C) → ℝ) (g : (Y → C) → ℝ) :
    iid (fun b : X ⊕ Y → C => f (b ∘ Sum.inl) * g (b ∘ Sum.inr)) = iid f * iid g := by
  unfold iid
  rw [Fintype.card_sum, pow_add, div_mul_div_comm,
    ← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow X Y C).symm, Fintype.sum_prod_type]
  simp only [Function.comp_def, Equiv.sumArrowEquivProdArrow_symm_apply_inl,
    Equiv.sumArrowEquivProdArrow_symm_apply_inr, ← mul_sum, ← sum_mul]

omit [Nonempty C] in
theorem iid_equiv (u : X ≃ Y) (f : (X → C) → ℝ) :
    iid (fun a => f (a ∘ u)) = iid f := by
  unfold iid
  rw [Fintype.card_congr u]
  exact congrArg (· / q C ^ Fintype.card Y)
    (Fintype.sum_equiv (u.symm.arrowCongr (Equiv.refl C)) _ _ (fun _ => rfl))

theorem iid_injective {u : X → Y} (hu : Function.Injective u) (f : (X → C) → ℝ) :
    iid (fun a => f (a ∘ u)) = iid f := by
  let Z := {y // y ∉ Set.range u}
  let e : X ⊕ Z ≃ Y := ((Equiv.ofInjective u hu).sumCongr (Equiv.refl Z)).trans
    (Equiv.sumCompl (fun y => y ∈ Set.range u))
  have hj := iid_joint f (fun _ : Z → C => 1)
  simp only [mul_one, iid_one] at hj
  refine (iid_equiv e (fun b => f (b ∘ Sum.inl))).trans hj

variable {V : Type*}

def componentMap (r : Setoid V) (x : X → V) :
    Quotient (r.comap x) → Quotient r := Quotient.map x (fun _ _ h => h)

omit [Fintype X] [DecidableEq X] in
theorem componentMap_inj (r : Setoid V) (x : X → V) :
    Function.Injective (componentMap r x) := by
  intro i j h
  obtain ⟨a,rfl⟩ := Quotient.mk_surjective i
  obtain ⟨b,rfl⟩ := Quotient.mk_surjective j
  exact Quotient.eq.mpr (show r (x a) (x b) from Quotient.eq.mp h)

variable [Fintype V] [DecidableEq V] (r : Setoid V) (x : X → V) (y : Y → V)
  (f : (X → C) → ℝ) (g : (Y → C) → ℝ)

omit [Nonempty C] in
theorem colour_iid (F : (V → C) → ℝ) :
    colourMean r F = iid (fun a : Quotient r → C => F (a ∘ Quotient.mk r)) := by
  rw [colourMean, colour_quotient, iid, components, Nat.card_eq_fintype_card]

theorem colour_restrict :
    colourMean r (fun c => f (c ∘ x)) = colourMean (r.comap x) f := by
  rw [colour_iid, colour_iid]
  exact iid_injective (componentMap_inj r x)
    (fun a => f (a ∘ Quotient.mk (r.comap x)))

theorem colour_independent (h : ∀ i j, ¬r (x i) (y j)) :
    colourMean r (fun c => f (c ∘ x) * g (c ∘ y)) =
      colourMean (r.comap x) f * colourMean (r.comap y) g := by
  have hs : ∀ i j, componentMap r x i ≠ componentMap r y j := by
    intro i j he
    obtain ⟨a,rfl⟩ := Quotient.mk_surjective i
    obtain ⟨b,rfl⟩ := Quotient.mk_surjective j
    exact h a b (Quotient.eq.mp he)
  rw [colour_iid, colour_iid, colour_iid, ← iid_joint]
  exact iid_injective ((componentMap_inj r x).sumElim (componentMap_inj r y) hs)
    (fun a => f ((a ∘ Sum.inl) ∘ Quotient.mk (r.comap x)) *
      g ((a ∘ Sum.inr) ∘ Quotient.mk (r.comap y)))

theorem colour_abs (F : (V → C) → ℝ) {M : ℝ} (h : ∀ c, |F c| ≤ M) :
    |colourMean r F| ≤ M := by
  have hq : 0 < q C := Nat.cast_pos.mpr Fintype.card_pos
  rw [colourMean, abs_div, abs_of_pos (pow_pos hq _), div_le_iff₀ (pow_pos hq _), mul_comm M]
  exact colour_sum_le r h

end Quench.FK
