module

public import Quench.FK.ColourBlocks

/-!
# Two samples with at most one common colour variable

After a common translation has been factored out of one sample,
a single shared variable does not couple the samples. The proof
uses an explicit permutation of colour assignments.
-/

@[expose] public section
noncomputable section

open Finset

namespace Quench.FK.Shared

open scoped Classical

variable {U X Y C : Type*} {l : X → U} {r : Y → U} {p : U}
    [AddCommGroup C]
def split (p : U) (l : X → U) (i : X) : Option U :=
  if l i = p then none else some (l i)

theorem injection (p : U) (hl : Function.Injective l) (hr : Function.Injective r)
    (h : ∀ i j, l i = r j → l i = p) :
    Function.Injective (Sum.elim (split p l) (some ∘ r)) := by
  have h₁ : Function.Injective (split p l) := by
    intro x y he
    apply hl
    unfold split at he
    split_ifs at he with hx hy hy <;> simp_all
  refine h₁.sumElim (Option.some_injective _ |>.comp hr) ?_
  intro i j he
  simp only [split,Function.comp_apply] at he
  split at he
  · contradiction
  rename_i hh
  exact hh (h i j (Option.some.inj he))

def changes (p : U) (l : X → U) : Option U → Prop
  | .none => False
  | .some u => u ≠ p ∧ u ∈ Set.range l

def shift (p : U) (l : X → U) : Equiv.Perm (Option U → C) where
  toFun a i := if changes p l i then a i + (a none - a (some p)) else a i
  invFun a i := if changes p l i then a i - (a none - a (some p)) else a i
  left_inv a := by
    funext i
    simp only [show changes p l none = False from rfl,
      show ¬changes p l (some p) by simp [changes],ite_false]
    split <;> simp
  right_inv a := by
    funext i
    simp only [show changes p l none = False from rfl,
      show ¬changes p l (some p) by simp [changes],ite_false]
    split <;> simp

theorem shift_left (a : Option U → C) (l : X → U) (p : U) :
    shift p l a ∘ split p l = fun i => a (some (l i)) + (a none - a (some p)) := by
  funext i
  by_cases he : l i = p
  · simp [split,shift,he,changes]
  simp [shift,split,he,changes]

theorem shift_right (a : Option U → C) (h : ∀ i j, l i = r j → l i = p) :
    shift p l a ∘ some ∘ r = a ∘ some ∘ r := by
  funext j
  have hn : ¬changes p l (some (r j)) := by
    rintro ⟨hn,i,hi⟩
    exact hn (hi.symm.trans (h i j hi))
  simp [shift,hn]

variable [Fintype U] [Fintype X] [Fintype Y] [DecidableEq U] [DecidableEq X] [DecidableEq Y]
    [Fintype C]

theorem joint (f : (X → C) → ℝ) (g : (Y → C) → ℝ)
    (hl : Function.Injective l) (hr : Function.Injective r)
    (h : ∀ i j, l i = r j → l i = p)
    (hf : ∀ a b, f (fun i => a i + b) = f a) :
    iid (fun a => f (a ∘ l) * g (a ∘ r)) = iid f * iid g := by
  rw [← iid_injective (Option.some_injective _) (fun a => f (a ∘ l) * g (a ∘ r)),← iid_joint]
  refine Eq.trans ?_ (iid_injective (injection p hl hr h)
    (fun a : X ⊕ Y → C => f (a ∘ Sum.inl) * g (a ∘ Sum.inr)))
  unfold iid
  congr 1
  refine Fintype.sum_equiv (shift p l) _ _ fun a => ?_
  change f ((a ∘ some) ∘ l) * g ((a ∘ some) ∘ r) =
    f (shift p l a ∘ split p l) * g (shift p l a ∘ some ∘ r)
  rw [shift_left,shift_right _ h,hf (fun i => a (some (l i)))]
  rfl


theorem colours (s : Setoid U) (f : (X → C) → ℝ) (g : (Y → C) → ℝ)
    (h : ∀ i j, s (l i) (r j) → s (l i) p)
    (hf : ∀ a b, f (fun i => a i + b) = f a) :
    colourMean s (fun c => f (c ∘ l) * g (c ∘ r)) =
      colourMean (s.comap l) f * colourMean (s.comap r) g := by
  rw [colour_iid,colour_iid,colour_iid]
  have hs (i j) (he : componentMap s l i = componentMap s r j) :
      componentMap s l i = Quotient.mk s p := by
    obtain ⟨x,rfl⟩ := Quotient.mk_surjective i
    obtain ⟨y,rfl⟩ := Quotient.mk_surjective j
    exact Quotient.eq.mpr (h x y (Quotient.eq.mp he))
  exact joint (fun a => f (a ∘ Quotient.mk (s.comap l)))
    (fun a => g (a ∘ Quotient.mk (s.comap r))) (componentMap_inj _ _)
    (componentMap_inj _ _) hs (fun a b => hf _ b)
end Quench.FK.Shared
end
