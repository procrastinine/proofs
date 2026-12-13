module

public import Quench.FK.Shield

/-!
# Arbitrary boundary colour patterns

Wiring together the vertices which receive the same colour leaves at
most one mark per colour. The reduction is applied to each spin sum,
so the argument also works when a matrix insertion changes the
identifications across its cut.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK

variable {V E C J : Type*}

/-- The identifications forced by the prescribed colour pattern. -/
@[instance_reducible]
def forced (z : J → V) (d : J → C) := (Setoid.ker d).map z

def representative (z : J → V) (d : J → C) : Set.range d → V :=
  z ∘ Function.surjInv (Set.rangeFactorization_surjective (f := d))

theorem pin_reduce (z : J → V) (d : J → C) (c : V → C) :
    c ∘ z = d ↔ forced z d ≤ Setoid.ker c ∧ c ∘ representative z d = Subtype.val := by
  let w := Function.surjInv (Set.rangeFactorization_surjective (f := d))
  have hw (j : Set.range d) : d (w j) = j.val :=
    congrArg Subtype.val (Function.surjInv_eq (Set.rangeFactorization_surjective (f := d)) j)
  unfold forced
  rw [Setoid.gc_map_comap]
  constructor
  · intro he
    refine ⟨?_, funext fun j => ?_⟩
    · intro i j hij
      change (c ∘ z) i = (c ∘ z) j
      rw [he]
      exact hij
    · change (c ∘ z) (w j) = j.val
      rw [he]
      exact hw j
  · rintro ⟨hk,he⟩
    funext j
    let i := Set.rangeFactorization d j
    have hi : d j = d (w i) := (hw i).symm
    have hc : c (z j) = c (z (w i)) := hk hi
    exact hc.trans (congrFun he i)

variable [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] [Fintype J]

namespace Model

variable (P : Model V E) (r s : Setoid V) (T : Finset E)

theorem pattern_sum (z : J → V) (d : J → C) (f : (V → C) → ℝ) :
    P.spinTotal r T (fun c => pins z d c * f c) =
      P.spinTotal (r ⊔ forced z d) T
        (fun c => pins (representative z d) Subtype.val c * f c) := by
  rw [← impose]
  apply congrArg (P.spinTotal r T)
  funext c
  simp [pins, Potts.δ, pin_reduce z d c, ite_mul, ite_and]

theorem pattern_value (z : J → V) (d : J → C) :
    P.spinTotal (r ⊔ s) T (pins z d) =
      P.spinTotal (r ⊔ forced z d ⊔ s) T (pins (representative z d) Subtype.val) := by
  have h := P.pattern_sum (r ⊔ s) T z d (fun _ => 1)
  rw [sup_right_comm r s] at h
  simpa only [mul_one] using h

variable [Nonempty C] [DecidableEq E] (A B : Finset E)

theorem pattern_bound (hAB : Disjoint A B) (hq : P.q = Potts.q C)
    (z : J → V) (d : J → C)
    (compatible : ∃ c : V → C, r ⊔ s ≤ Setoid.ker c ∧ c ∘ z = d)
    {f : (V → C) → ℝ} (hf : Invariant f) {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 < ε)
    (D : P.Screen (r ⊔ forced z d) s A B (representative z d) ε)
    (hu : ∀ ξ ⊆ B, ∀ J ∈ (offDiag (Set.range d)).powerset,
      |P.insertion (r ⊔ forced z d ⊔ links P.ends ξ ⊔
        links (Prod.map (representative z d) (representative z d)) J) s A f| ≤ L) :
    0 < P.spinTotal (r ⊔ s) (A ∪ B) (pins z d) ∧
    |P.spinTotal r (A ∪ B) (fun c => pins z d c * f c) /
      P.spinTotal (r ⊔ s) (A ∪ B) (pins z d)| ≤
        (2 ^ (Fintype.card C * Fintype.card C) * P.q ^ Fintype.card C / ε) * L := by
  obtain ⟨c,hc,hz⟩ := compatible
  obtain ⟨hw,he⟩ := (pin_reduce z d c).mp hz
  have hr : Apart (representative z d) (r ⊔ forced z d ⊔ s) :=
    apart_of_pins Subtype.val_injective (by rw [sup_right_comm]; exact sup_le hc hw) he
  rw [pattern_value, pattern_sum]
  exact ⟨P.pins_positive _ _ _ hq Subtype.val_injective hr,
    P.fixed_colours _ _ A B _ hAB hq Subtype.val_injective hr hf hL hε D hu⟩

end Model

end Quench.FK
