module

public import Mathlib.Order.Setoid.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Card
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Connecting vertices of a finite random-cluster graph

A partition of the vertices records boundary conditions, including
identifications caused by a previous disclosure. Adding a wire or an open
edge takes the supremum with one more partition. The component count
includes all isolated vertices.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK

variable {V E : Type*}

/-- A single identification. Its two ends need not be different. -/
def wire (a : V × V) : Setoid V :=
  Relation.EqvGen.setoid (fun x y => x = a.1 ∧ y = a.2)

theorem wired (a : V × V) : wire a a.1 a.2 :=
  Relation.EqvGen.rel _ _ ⟨rfl, rfl⟩

theorem wire_le {a : V × V} {r : Setoid V} : wire a ≤ r ↔ r a.1 a.2 := by
  refine ⟨fun h => h (wired a), fun h => Setoid.eqvGen_le ?_⟩
  rintro _ _ ⟨rfl, rfl⟩
  exact h

theorem wire_ker {C : Type*} {a : V × V} {c : V → C} :
    wire a ≤ Setoid.ker c ↔ c a.1 = c a.2 := wire_le

theorem wire_comm (a b : V × V) (r : Setoid V) :
    r ⊔ wire a ⊔ wire b = r ⊔ wire b ⊔ wire a :=
  sup_right_comm _ _ _

/-- Number of components after the identifications. -/
def components (r : Setoid V) := Nat.card (Quotient r)

private def collapse (r : Setoid V) (a : V × V) (h : ¬r a.1 a.2) :
    V → {x : Quotient r // x ≠ Quotient.mk r a.2} :=
  fun x => if k : r x a.2 then ⟨Quotient.mk r a.1, mt Quotient.eq.mp h⟩
    else ⟨Quotient.mk r x, mt Quotient.eq.mp k⟩

private theorem collapse_onto (r : Setoid V) (a : V × V) (h : ¬r a.1 a.2) :
    Function.Surjective (collapse r a h) := by
  rintro ⟨y, hy⟩
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective y
  exact ⟨x, Subtype.ext (by simp [collapse, mt Quotient.eq.mpr hy])⟩

private theorem collapse_ker (r : Setoid V) (a : V × V) (h : ¬r a.1 a.2) :
    r ⊔ wire a = Setoid.ker (collapse r a h) := by
  refine le_antisymm (sup_le ?_ (wire_ker.mpr ?_)) ?_
  · intro x y hxy
    change collapse r a h x = collapse r a h y
    have he : r x a.2 ↔ r y a.2 := ⟨r.trans' (r.symm' hxy), r.trans' hxy⟩
    apply Subtype.ext
    by_cases hx : r x a.2
    · simp [collapse, hx, he.mp hx]
    · simp [collapse, hx, mt he.mpr hx, Quotient.eq.mpr hxy]
  · simp [collapse, h]
  · intro x y hxy
    have hs : r ≤ r ⊔ wire a := le_sup_left
    have ha : (r ⊔ wire a) a.1 a.2 := wire_le.mp le_sup_right
    have he : (collapse r a h x).val = (collapse r a h y).val :=
      congrArg Subtype.val (Setoid.ker_def.mp hxy)
    by_cases hx : r x a.2 <;> by_cases hy : r y a.2
    · exact hs (r.trans' hx (r.symm' hy))
    · simp only [collapse, dite_eq_left hx, dite_eq_right hy, Quotient.eq] at he
      exact (r ⊔ wire a).trans' (hs hx)
        ((r ⊔ wire a).trans' ((r ⊔ wire a).symm' ha) (hs he))
    · simp only [collapse, dite_eq_right hx, dite_eq_left hy, Quotient.eq] at he
      exact (r ⊔ wire a).trans' (hs he)
        ((r ⊔ wire a).trans' ha (hs (r.symm' hy)))
    · simp only [collapse, dite_eq_right hx, dite_eq_right hy, Quotient.eq] at he
      exact hs he

theorem merge_components [Finite V] (r : Setoid V) (a : V × V) (h : ¬r a.1 a.2) :
    components (r ⊔ wire a) + 1 = components r := by
  let := Fintype.ofFinite (Quotient r)
  have : Nonempty (Quotient r) := ⟨Quotient.mk r a.1⟩
  unfold components
  rw [collapse_ker r a h,
    Nat.card_congr (Setoid.quotientKerEquivOfSurjective _ (collapse_onto r a h)),
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl (fun x => x = Quotient.mk r a.2)]
  simp [Nat.sub_add_cancel Fintype.card_pos]

/-- Transitive closure of all open edges. The edge type can have loops
and parallel edges, since endpoints form a separate map. -/
def links (ends : E → V × V) (ω : Finset E) : Setoid V :=
  ω.sup fun e => wire (ends e)

@[simp] theorem links_empty (ends : E → V × V) : links ends ∅ = ⊥ := by simp [links]

theorem links_insert [DecidableEq E] (ends : E → V × V) (e : E) (ω : Finset E) :
    links ends (insert e ω) = wire (ends e) ⊔ links ends ω :=
  Finset.sup_insert

theorem links_union [DecidableEq E] (ends : E → V × V) (ω ξ : Finset E) :
    links ends (ω ∪ ξ) = links ends ω ⊔ links ends ξ := Finset.sup_union

theorem links_mono (ends : E → V × V) : Monotone (links ends) :=
  fun _ _ h => Finset.sup_mono h

theorem links_le {ends : E → V × V} {ω : Finset E} {r : Setoid V} :
    links ends ω ≤ r ↔ ∀ e ∈ ω, r (ends e).1 (ends e).2 := by
  simp only [links, Finset.sup_le_iff, wire_le]

theorem after_wire (r : Setoid V) (a b : V × V) :
    (r ⊔ wire a) b.1 b.2 ↔
      r b.1 b.2 ∨ (r b.1 a.1 ∧ r b.2 a.2) ∨ (r b.1 a.2 ∧ r b.2 a.1) := by
  have hs : r ≤ r ⊔ wire a := le_sup_left
  have ha : (r ⊔ wire a) a.1 a.2 := wire_le.mp le_sup_right
  constructor
  · intro hb
    by_cases h : r a.1 a.2
    · rw [sup_eq_left.mpr (wire_le.mpr h)] at hb
      exact Or.inl hb
    rw [collapse_ker r a h, Setoid.ker_def] at hb
    have he := congrArg Subtype.val hb
    by_cases hx : r b.1 a.2 <;> by_cases hy : r b.2 a.2
    · exact Or.inl (r.trans' hx (r.symm' hy))
    · simp only [collapse, dite_eq_left hx, dite_eq_right hy, Quotient.eq] at he
      exact Or.inr (Or.inr ⟨hx, r.symm' he⟩)
    · simp only [collapse, dite_eq_right hx, dite_eq_left hy, Quotient.eq] at he
      exact Or.inr (Or.inl ⟨he, hy⟩)
    · simp only [collapse, dite_eq_right hx, dite_eq_right hy, Quotient.eq] at he
      exact Or.inl he
  · rintro (h | ⟨h, k⟩ | ⟨h, k⟩)
    · exact hs h
    · exact (r ⊔ wire a).trans' (hs h) ((r ⊔ wire a).trans' ha (hs (r.symm' k)))
    · exact (r ⊔ wire a).trans' (hs h)
        ((r ⊔ wire a).trans' ((r ⊔ wire a).symm' ha) (hs (r.symm' k)))

theorem drop_at_most [Finite V] (r : Setoid V) (a : V × V) :
    components r ≤ components (r ⊔ wire a) + 1 := by
  by_cases h : r a.1 a.2
  · rw [sup_eq_left.mpr (wire_le.mpr h)]
    exact Nat.le_succ _
  · exact (merge_components r a h).symm.le

theorem drop_many [Finite V] (r : Setoid V) (ends : E → V × V) (ω : Finset E) :
    components r ≤ components (r ⊔ links ends ω) + ω.card := by
  induction ω using Finset.induction_on generalizing r with
  | empty => simp
  | @insert e s he ih =>
    rw [links_insert, ← sup_assoc, card_insert_of_notMem he, ← add_assoc]
    exact (drop_at_most r (ends e)).trans (Nat.succ_le_succ (ih _))

def linked (r : Setoid V) (a : V × V) : ℝ := if r a.1 a.2 then 1 else 0

theorem linked_mem (r : Setoid V) (a : V × V) :
    linked r a ∈ Set.Icc (0 : ℝ) 1 := by
  unfold linked
  split <;> simp

theorem linked_mono {r s : Setoid V} (h : r ≤ s) (a : V × V) :
    linked r a ≤ linked s a := by
  by_cases hr : r a.1 a.2
  · simp [linked, hr, h hr]
  · rw [show linked r a = 0 by simp [linked, hr]]
    exact (linked_mem s a).1

end Quench.FK
