module

public import Mbl.Localization.Heavy.Rotation

/-!
# Removing and regrouping near-identity unitaries

Products are taken in the specified order. No commutativity is needed
for the deletion estimate. Two groups can be separated in the product
when each member of one commutes with every member of the other.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization.Heavy

open Mbl.Memory


namespace Circuit

variable {K A : Type*} [CStarAlgebra A]

/-- The ordered product of the gates in a list. -/
def product (f : K → A) (l : List K) := (l.map f).prod

/-- Keep the gates satisfying p in their original order. -/
def retain (p : K → Prop) (l : List K) : List K := by
  classical
  exact l.filter (fun x => decide (p x))

@[simp] lemma product_nil (f : K → A) : product f [] = 1 := rfl

@[simp] lemma product_cons (f : K → A) (x : K) (l : List K) :
    product f (x :: l) = f x * product f l := rfl

@[simp] lemma retain_nil (p : K → Prop) : retain p [] = [] := rfl

@[simp] lemma mem_retain {x : K} {p : K → Prop} {l : List K} :
    x ∈ retain p l ↔ x ∈ l ∧ p x := by simp [retain]

lemma retain_of_pos {p : K → Prop} {x : K} (hx : p x) (l : List K) :
    retain p (x::l) = x::retain p l := by simp [retain,hx]

lemma retain_of_neg {p : K → Prop} {x : K} (hx : ¬p x) (l : List K) :
    retain p (x::l) = retain p l := by simp [retain,hx]

lemma product_unitary {f : K → A} (hf : ∀ i, f i ∈ unitary A) (l : List K) :
    product f l ∈ unitary A := by
  induction l with
  | nil => exact one_mem _
  | cons x l ih => exact (unitary _).mul_mem (hf x) ih

lemma product_commute {f : K → A} {u : A} {l : List K}
    (h : ∀ i ∈ l, Commute u (f i)) : Commute u (product f l) := by
  induction l with
  | nil => exact Commute.one_right _
  | cons x l ih =>
    exact (h x (List.mem_cons_self ..)).mul_right
      (ih (fun i hi => h i (List.mem_cons_of_mem _ hi)))

theorem regroup {f : K → A} (l : List K) (p : K → Prop)
    (hc : ∀ x ∈ l, ∀ y ∈ l, p x → ¬ p y → Commute (f x) (f y)) :
    product f l = product f (retain p l) * product f (retain (fun x => ¬p x) l) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hh := ih fun i hi j hj => hc i (List.mem_cons_of_mem x hi)
      j (List.mem_cons_of_mem x hj)
    by_cases hx : p x
    · rw [retain_of_pos hx, retain_of_neg (p := fun i => ¬p i) (not_not.mpr hx),
        product_cons, product_cons, hh, mul_assoc]
    · have he : Commute (f x) (product f (retain p l)) :=
        product_commute fun i hi => (hc i (List.mem_cons_of_mem _ (mem_retain.mp hi).1)
          x (List.mem_cons_self ..) (mem_retain.mp hi).2 hx).symm
      rw [retain_of_neg hx, retain_of_pos (p := fun i => ¬p i) hx, product_cons,
        product_cons, hh, ← mul_assoc, he.eq, mul_assoc]

/-- Sum of the operator distances to the identity of the deleted gates. -/
def cost (f : K → A) (p : K → Prop) (l : List K) :=
  ((retain (fun x => ¬p x) l).map (fun x => ‖f x - 1‖)).sum

/-- Telescoping in operator norm. The estimate also applies when
some of the gates are repeated in the product. -/
theorem delete {f : K → A} (hf : ∀ i, f i ∈ unitary A) (l : List K) (p : K → Prop) :
    ‖product f l - product f (retain p l)‖ ≤ cost f p l := by
  induction l with
  | nil => simp [cost]
  | cons x l ih =>
    by_cases hx : p x
    · rw [retain_of_pos hx, product_cons, product_cons, ← mul_sub,
        CStarRing.norm_mem_unitary_mul _ (hf x)]
      unfold cost
      rw [retain_of_neg (p := fun i => ¬p i) (not_not.mpr hx)]
      exact ih
    · rw [retain_of_neg hx, product_cons]
      unfold cost
      rw [retain_of_pos (p := fun i => ¬p i) hx, List.map_cons, List.sum_cons]
      refine (norm_sub_le_norm_sub_add_norm_sub _ (product f l) _).trans
        (add_le_add ?_ ih)
      rw [← sub_one_mul, CStarRing.norm_mul_mem_unitary _ (product_unitary hf _)]

end Circuit

end Mbl.Localization.Heavy
