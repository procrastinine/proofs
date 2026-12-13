module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# How many other tests can a fixed interval meet?

Failures sharing a nominal starting position and a length are grouped
as one event. Their deterministic supports may be arbitrary subsets
of the indicated intervals. Counting integer positions in a larger
interval bounds the number of possible neighbors at every length.
-/

@[expose] public section

noncomputable section

namespace Mbl.Intervals

open Finset

/-- Containment in an interval of radius R times the length scale. -/
def Within (S : Set ℤ) (y : ℤ) (R w : ℕ) : Prop :=
  ∀ x ∈ S, |x-y| ≤ (R : ℤ)*w

/-- A distinct pair of position and length indexes each grouped test. -/
structure Geometry {I : Type*} (S : I → Set ℤ) (y : I → ℤ) (w : I → ℕ) (R : ℕ) : Prop where
  positive : ∀ i, 1 ≤ w i
  separated : Function.Injective (fun i => (y i,w i))
  near : ∀ i, Within (S i) (y i) R (w i)

variable {I : Type*} {S : I → Set ℤ} {y : I → ℤ} {w : I → ℕ} {R : ℕ}

namespace Geometry

variable (h : Geometry S y w R)

include h in
lemma count (t : Finset I) (k : ℕ) (Z : Finset ℤ)
    (hz : ∀ i ∈ t, w i = k → y i ∈ Z) :
    (t.filter (fun i => w i = k)).card ≤ Z.card := by
  refine card_le_card_of_injOn y (fun i hi =>
    hz i (mem_filter.mp hi).1 (mem_filter.mp hi).2) ?_
  intro i hi j hj he
  exact h.separated (Prod.ext he ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm))

include h in
lemma positions (t : Finset I) (k : ℕ) :
    (t.filter (fun i => w i = k)).card ≤ (t.image y).card :=
  h.count t k _ (fun _ hi _ => mem_image_of_mem _ hi)

include h in
/-- The count at one length depends only on the two lengths and the
support radius, even if the test family ranges over many volumes. -/
theorem neighbors {W : Set ℤ} {z : ℤ} {m : ℕ} (hw : Within W z R m)
    (t : Finset I) (ht : ∀ j ∈ t, ¬ Disjoint W (S j)) (k : ℕ) :
    (t.filter (fun i => w i = k)).card ≤ 2*R*(m+k)+1 := by
  let r := (R : ℤ) * ((m : ℤ)+k)
  refine (h.count t k (Icc (z-r) (z+r)) ?_).trans ?_
  · intro j hj hk
    obtain ⟨x,hx,hx'⟩ := Set.not_disjoint_iff.mp (ht j hj)
    have hd := (h.near j) x hx'
    rw [hk,abs_sub_comm] at hd
    have he : |y j-z| ≤ r := by
      refine (abs_sub_le (y j) x z).trans ((add_le_add hd (hw x hx)).trans_eq ?_)
      unfold r
      ring
    rw [mem_Icc]
    exact ⟨by linarith [(abs_le.mp he).1],by linarith [(abs_le.mp he).2]⟩
  · rw [Int.card_Icc]
    have he : z+r+1-(z-r) = ((2*R*(m+k)+1 : ℕ) : ℤ) := by
      unfold r
      push_cast
      ring
    rw [he,Int.toNat_natCast]

include h in
theorem neighbors_product {W : Set ℤ} {z : ℤ} {m : ℕ} (hw : Within W z R m)
    (t : Finset I) (ht : ∀ j ∈ t, ¬ Disjoint W (S j)) {k : ℕ} (hk : 1 ≤ k) :
    (t.filter (fun i => w i = k)).card ≤ ((2*R+1)*(m+1))*k := by
  have hm : m+k ≤ (m+1)*k := by nlinarith [Nat.mul_le_mul_left m hk]
  have hl : 1 ≤ (m+1)*k := (by omega : 1 ≤ m+k).trans hm
  refine (h.neighbors hw t ht k).trans ?_
  linarith [Nat.mul_le_mul_left (2*R) hm]

end Geometry

end Mbl.Intervals
