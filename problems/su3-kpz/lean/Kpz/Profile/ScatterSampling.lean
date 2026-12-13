import Kpz.Profile.LimitPoisson

/-!
# The two signed sublists of a finite sample

The sampled marks are indexed by a finite initial segment. An activity
condition can remove a mark on one side of a coupling. The remaining
indices are separated by sign and retain their original order within
each sublist.
-/

noncomputable section

set_option linter.unusedSectionVars false

open MeasureTheory

namespace Kpz.Profile.Scatter

variable {X Y : Type*}

def sampleMarks (f : X → Y) (s : Sample X) : Fin s.1 → Y := fun i => f (s.2 i.val)

open Classical in
def selection (A S : Set X) (s : Sample X) : Fin s.1 → Bool :=
  fun i => decide (s.2 i.val ∈ A ∩ S)

def positiveList (A S : Set X) (s : Sample X) : List (Fin s.1) :=
  (List.finRange s.1).filter (selection A S s)

def negativeList (A S : Set X) (s : Sample X) : List (Fin s.1) := positiveList A Sᶜ s

variable {A S : Set X} {s : Sample X} {i : Fin s.1}

lemma mem_positiveList : i ∈ positiveList A S s ↔ s.2 i.val ∈ A ∧ s.2 i.val ∈ S := by
  simp [positiveList, selection, Set.mem_inter_iff]

lemma mem_negativeList : i ∈ negativeList A S s ↔ s.2 i.val ∈ A ∧ s.2 i.val ∉ S := by
  rw [negativeList, mem_positiveList]
  rfl

lemma signedLists_nodup (A S : Set X) (s : Sample X) :
    (positiveList A S s ++ negativeList A S s).Nodup := by
  refine List.nodup_append.mpr ⟨(List.nodup_finRange _).filter _,
    (List.nodup_finRange _).filter _, ?_⟩
  rintro i hi j hj rfl
  exact (mem_negativeList.mp hj).2 (mem_positiveList.mp hi).2

lemma signedLists_size (A S : Set X) (s : Sample X) :
    (positiveList A S s).length + (negativeList A S s).length ≤ s.1 := by
  have h := (signedLists_nodup A S s).length_le_card
  rwa [List.length_append, Fintype.card_fin] at h

lemma positiveList_active (S : Set X) (h : ∀ i : Fin s.1, s.2 i.val ∈ A) :
    positiveList A S s = positiveList Set.univ S s := by
  have he : selection A S s = selection Set.univ S s := by
    funext j
    simp [selection, h j]
  rw [positiveList, positiveList, he]

lemma negativeList_active (S : Set X) (h : ∀ i : Fin s.1, s.2 i.val ∈ A) :
    negativeList A S s = negativeList Set.univ S s :=
  positiveList_active Sᶜ h

variable [MeasurableSpace X]

lemma measurable_sampleMarks [MeasurableSpace Y] {f : X → Y} (hf : Measurable f) (m : ℕ) :
    Measurable (β := Fin m → Y) (fun x : ℕ → X => (sampleMarks f (m, x) : Fin m → Y)) :=
  Measurable.of_eval fun i => hf.comp (measurable_pi_apply i.val)

lemma measurable_selection (hA : MeasurableSet A) (hS : MeasurableSet S) (m : ℕ) :
    Measurable (β := Fin m → Bool) (fun x : ℕ → X => (selection A S (m, x) : Fin m → Bool)) := by
  classical
  refine Measurable.of_eval fun i => ?_
  have h : MeasurableSet {x : ℕ → X | x i.val ∈ A ∩ S} :=
    (measurable_pi_apply i.val) (hA.inter hS)
  apply measurable_to_bool
  convert h using 1
  ext x
  simp [selection]

end Kpz.Profile.Scatter
