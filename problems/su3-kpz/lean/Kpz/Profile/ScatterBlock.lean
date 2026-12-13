import Kpz.Profile.ScatterRegister

/-!
# A block crossing and its intermediate permutations

To interchange two ordered lists, move the last label of the first list
through the second list, then repeat for each preceding label. Every
remaining sequence of gates represents a single permutation of the same
set of labels. This lets us estimate variation independently of how many
steps have already been taken.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix MeasureTheory Kpz.Profile.Interchange
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

variable {α d ι : Type} [Fintype α] [DecidableEq α] [Fintype d] [DecidableEq d] [Nonempty d]
  [Fintype ι] [DecidableEq ι] [Nonempty ι] {ν : α → Measure (Plane d)}
  [∀ i, IsProbabilityMeasure (ν i)] {s : α → RowLabel} {L M R : List α}


/-- A sequence of successive refactorizations of one list. -/
inductive Stages (s : α → RowLabel) : List α → List (Interchange ι (α → Plane d) (Measure.pi ν)) → List α → Prop where
  | nil (L : List α) : Stages s L [] L
  | cons {L M R : List α} {J : (Interchange ι (α → Plane d) (Measure.pi ν))} {G : List (Interchange ι (α → Plane d) (Measure.pi ν))} :
      Reorders s L M J.T → Stages s M G R → Stages s L (J :: G) R

namespace Stages

variable {G H : List (Interchange ι (α → Plane d) (Measure.pi ν))}

lemma reorders (h : Stages s L G R) : Reorders s L R (chain G).T := by
  induction h with
  | nil => exact Reorders.identity _ _
  | cons h _ ih => exact ih.comp h

lemma append (h : Stages s L G M) (k : Stages s M H R) : Stages s L (G ++ H) R := by
  induction h with
  | nil => exact k
  | cons h _ ih => exact .cons h (ih k)

lemma tail (h : Stages s L (G ++ H) R) :
    ∃ M, L.Perm M ∧ Reorders s M R (chain H).T := by
  induction G generalizing L with
  | nil => exact ⟨L, List.Perm.refl _, h.reorders⟩
  | cons J G ih =>
    cases h with
    | cons hJ hG =>
      obtain ⟨M, hp, hr⟩ := ih hG
      exact ⟨M, hJ.perm.trans hp, hr⟩

end Stages

lemma Reorders.prefix {T : (α → Plane d) → α → Plane d}
    (P : List α) (hs : Separated s (P ++ L)) (h : Reorders s L R T) :
    Reorders s (P ++ L) (P ++ R) T := by
  induction P with
  | nil => exact h
  | cons i P ih => exact (ih hs.cons.2).cons i (fun hi => hs.cons.1 i hi rfl)

lemma Separated.drop_prefix (hs : Separated s (L ++ R)) : Separated s R :=
  (List.pairwise_append.mp hs).2.1

variable (J : α → α → (Interchange ι (α → Plane d) (Measure.pi ν)))

/-- Chronological order. An item from the left travels from left to
right through the entire right list before the next item starts. -/
def block (L R : List α) : List (Interchange ι (α → Plane d) (Measure.pi ν)) := L.reverse.flatMap (fun i => R.map (J i))

lemma block_cons (i : α) (L R : List α) :
    block J (i :: L) R = block J L R ++ R.map (J i) := by
  simp [block]

lemma block_length (L R : List α) : (block J L R).length = L.length * R.length := by
  induction L with
  | nil => simp [block]
  | cons i L ih => rw [block_cons, List.length_append, List.length_map, ih, List.length_cons,
      Nat.succ_mul]

lemma mem_block {A : (Interchange ι (α → Plane d) (Measure.pi ν))} (h : A ∈ block J L R) :
    ∃ i ∈ L, ∃ j ∈ R, J i j = A := by
  simpa only [block, List.mem_flatMap, List.mem_reverse, List.mem_map] using h

lemma cross_one (P : List α) (i : α) (R S : List α)
    (hs : Separated s (P ++ (i :: (R ++ S))))
    (h : ∀ j ∈ R, ∃ hne, (J i j).T = step s i j hne) :
    Stages s (P ++ (i :: (R ++ S))) (R.map (J i)) (P ++ (R ++ i :: S)) := by
  induction R generalizing P with
  | nil => exact .nil _
  | cons j R ih =>
    obtain ⟨hne, ht⟩ := h j (by simp)
    have hx : Reorders s (P ++ (i :: j :: (R ++ S))) (P ++ (j :: i :: (R ++ S))) (J i j).T := by
      rw [ht]
      exact (Reorders.swap hs.drop_prefix hne).prefix P hs
    refine Stages.cons hx ?_
    have hs' : Separated s ((P ++ [j]) ++ (i :: (R ++ S))) := by
      simpa using hs.perm hx.perm
    simpa using ih (P ++ [j]) hs' (fun k hk => h k (List.mem_cons_of_mem j hk))

lemma block_stages_aux (P L R : List α) (hs : Separated s (P ++ (L ++ R)))
    (h : ∀ i ∈ L, ∀ j ∈ R, ∃ hne, (J i j).T = step s i j hne) :
    Stages s (P ++ (L ++ R)) (block J L R) (P ++ (R ++ L)) := by
  induction L generalizing P with
  | nil =>
    simp only [block, List.reverse_nil, List.flatMap_nil, List.nil_append, List.append_nil]
    exact .nil _
  | cons i L ih =>
    have hpre : Stages s (P ++ (i :: L ++ R)) (block J L R) (P ++ i :: (R ++ L)) := by
      simpa using ih (P ++ [i]) (by simpa using hs) (fun k hk => h k (List.mem_cons_of_mem i hk))
    rw [block_cons]
    refine hpre.append ?_
    have hs' := hs.perm hpre.reorders.perm
    exact cross_one J P i R L hs' (h i (by simp))

theorem block_stages (hs : Separated s (L ++ R))
    (h : ∀ i ∈ L, ∀ j ∈ R, ∃ hne, (J i j).T = step s i j hne) :
    Stages s (L ++ R) (block J L R) (R ++ L) :=
  block_stages_aux J [] L R hs h

end Kpz.Profile.Scatter
