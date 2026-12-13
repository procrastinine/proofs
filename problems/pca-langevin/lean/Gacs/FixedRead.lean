import Gacs.CommonRotation

/-!
# Keeping the old value in a duplicate

A snapshot specifies the read coordinates, their original values,
and the present letters there. A single coupling can serve all
snapshots if the two string laws agree on the union of every pair
of possible read sets. Overwriting an already read coordinate does
not require information about the time of the read.
-/

noncomputable section
open Finset

namespace Gacs.Feedback

variable {I A H : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

structure Snapshot (I A : Type*) where
  seen : Finset I
  old : I → A
  now : I → A

namespace Snapshot

abbrev Copy (I A : Type*) := (I → A) × (I → A)

variable (s t : Snapshot I A)

def live (x : I → A) (i : I) := if i ∈ s.seen then s.now i else x i

def accepts (x : I → A) : Prop := ∀ i ∈ s.seen, x i = s.old i

instance (x : I → A) : Decidable (s.accepts x) := by
  unfold accepts
  infer_instance

def vector (a : (I → A) → ℝ) (x : Copy I A) :=
  if s.accepts x.1 ∧ x.2 = s.live x.1 then a x.1 else 0

def agree (x : I → A) :=
  s.accepts x ∧ t.accepts x ∧ s.live x = t.live x

instance (x : I → A) : Decidable (s.agree t x) := by
  unfold agree
  infer_instance

def test (x : I → A) : ℝ := if s.agree t x then 1 else 0

theorem overlap (a : (I → A) → ℝ) :
    pair (s.vector a) (t.vector a) = ∑ x, s.test t x * a x ^ 2 := by
  rw [pair, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  rw [sum_eq_single (s.live x)]
  · by_cases hs : s.accepts x
    · by_cases ht : t.accepts x
      · by_cases he : s.live x = t.live x <;> simp [vector,test,agree,hs,ht,he,sq]
      · simp [vector,test,agree,ht]
    · simp [vector,test,agree,hs]
  · intro y _ hy
    simp [vector,hy]
  · simp

omit [Fintype A] [Fintype I] [DecidableEq A] in
theorem agree_of_eq {x y : I → A} (h : ∀ i ∈ s.seen ∪ t.seen, x i = y i)
    (ha : s.agree t x) : s.agree t y := by
  obtain ⟨hp,hq,he⟩ := ha
  refine ⟨fun i hi => (h i (mem_union_left _ hi)).symm.trans (hp i hi),
    fun i hi => (h i (mem_union_right _ hi)).symm.trans (hq i hi),?_⟩
  funext i
  have hi := congrFun he i
  by_cases hs : i ∈ s.seen ∪ t.seen
  · simpa only [live, h i hs] using hi
  · simp only [mem_union,not_or] at hs
    simp [live,hs]

omit [Fintype A] in
theorem localized {x y : I → A} (h : ∀ i ∈ s.seen ∪ t.seen, x i = y i) :
    s.test t x = s.test t y := by
  have he : s.agree t x ↔ s.agree t y :=
    ⟨s.agree_of_eq t h, s.agree_of_eq t fun i hi => (h i hi).symm⟩
  simp only [test,he]

def EqualLaw (a b : (I → A) → ℝ) (F : Finset I) :=
  ∀ f : (I → A) → ℝ, (∀ x y, (∀ i ∈ F, x i = y i) → f x = f y) →
    ∑ x, f x * a x ^ 2 = ∑ x, f x * b x ^ 2

theorem common [Fintype H] (a b : (I → A) → ℝ) (r : H → Snapshot I A)
    (h : ∀ i j, EqualLaw a b ((r i).seen ∪ (r j).seen)) :
    ∃ c : Coupling (Copy I A), ∀ i,
        c.fwd ((r i).vector a) = (r i).vector b ∧
        c.rev ((r i).vector b) = (r i).vector a := by
  apply Coupling.gram
  intro i j
  rw [overlap, overlap]
  exact h i j _ fun _ _ => localized _ _

end Snapshot
end Gacs.Feedback
