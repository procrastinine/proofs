module

public import Quench.FK.Exploration

/-!
# Ordered cuts of a finite graph

Edges in step j have both endpoints in rows j and j+1. A partial
identification supported up to row j cannot affect connections to
its right once the entire row has been identified.
-/

@[expose] public section
noncomputable section

open Finset

namespace Quench.FK

open scoped Classical

variable {V E : Type*} {P : Model V E} {r s : Setoid V} {T F : Finset E}
    {a : V × V} {x u v : V} {e : E} {j : ℕ}

/-- A choice of time coordinate for vertices and time step for edges. -/
structure Slices (P : Model V E) where
  row : V → ℕ
  step : E → ℕ
  first : ∀ e, row (P.ends e).1 ∈ Set.Icc (step e) (step e+1)
  last : ∀ e, row (P.ends e).2 ∈ Set.Icc (step e) (step e+1)

namespace Slices

variable {S : Slices P}

def Left (S : Slices P) (j : ℕ) (r : Setoid V) :=
  ∀ ⦃u v⦄, r u v → u = v ∨ S.row u ≤ j ∧ S.row v ≤ j

def Full (S : Slices P) (j : ℕ) (r : Setoid V) :=
  ∀ ⦃u v⦄, S.row u = j → S.row v = j → r u v

theorem left_bot (S : Slices P) (j : ℕ) : S.Left j ⊥ := fun _ _ h => Or.inl h

theorem Left.mono (h : S.Left j s) (hr : r ≤ s) : S.Left j r :=
  fun _ _ ha => h (hr ha)

theorem Left.upper (h : S.Left j r) (hu : S.row u ≤ j) (huv : r u v) :
    S.row v ≤ j :=
  (h huv).elim (fun e => e ▸ hu) And.right

theorem Left.wire (h : S.Left j r) (ha : S.row a.1 ≤ j) (hb : S.row a.2 ≤ j) :
    S.Left j (r ⊔ FK.wire a) := by
  intro u v huv
  rw [after_wire r a (u,v)] at huv
  rcases huv with hh|⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact h hh
  · exact .inr ⟨h.upper ha (r.symm' h₁), h.upper hb (r.symm' h₂)⟩
  exact .inr ⟨h.upper hb (r.symm' h₁), h.upper ha (r.symm' h₂)⟩

theorem Left.step (h : S.Left j r) (he : S.step e < j) :
    S.Left j (r ⊔ FK.wire (P.ends e)) :=
  h.wire ((S.first e).2.trans he) ((S.last e).2.trans he)

theorem Left.interface (h : S.Left j r) (hu : S.row u < j)
    (he : j ≤ S.step e) (ht : Touch u r (P.ends e)) :
    ∃ w, S.row w = j ∧ r w u := by
  rcases ht with ht|ht
  · exact ⟨_, le_antisymm (h.upper hu.le (r.symm' ht)) (he.trans (S.first e).1),ht⟩
  exact ⟨_, le_antisymm (h.upper hu.le (r.symm' ht)) (he.trans (S.last e).1),ht⟩

theorem Full.mono (h : S.Full j r) (hr : r ≤ s) : S.Full j s :=
  fun _ _ hx hy => hr (h hx hy)

theorem Left.eq_on_right (h : S.Left j s) (hf : S.Full j r) (hr : r ≤ s)
    (hu : j ≤ S.row u) (hv : j ≤ S.row v) : s u v ↔ r u v := by
  refine ⟨fun hs => ?_,fun hr' => hr hr'⟩
  rcases h hs with rfl|⟨hu',hv'⟩
  · exact r.refl' _
  exact hf (le_antisymm hu' hu) (le_antisymm hv' hv)

end Slices

end Quench.FK
end
