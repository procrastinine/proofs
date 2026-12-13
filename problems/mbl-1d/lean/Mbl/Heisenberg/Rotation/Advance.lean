module

public import Mbl.Heisenberg.Rotation.Power

/-!
# A finite rotation step on sets of trees

The linear cancellation discards the selected terms. Every term
created by a commutator has a strictly longer assigned interval.
Thus other intervals of the current length can be processed with
exactly the same diagonal Hamiltonian.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation.Pool

open Finset
open scoped Classical

variable {b : Grid} {I : Span} {d : Data b} {F : Corrections b}
  {W T K Q : ℝ} {ω : Sample} {X Y : Tree b} {S V : Pool b} {n : ℕ}

lemma climb_split (S V : Pool b) (I : Span) (n : ℕ) :
    climb S V n = climb S (V.keep I) n ∪ climb S (V.pick I) n := by
  induction n with
  | zero =>
    ext X
    simp only [climb,mem_union,mem_keep,mem_pick]
    tauto
  | succ n ih =>
    ext X
    simp only [climb,mem_attach,ih,mem_union]
    grind

lemma climb_disjoint (hg : S.Generator I) (hr : V.Ready I) (n : ℕ) :
    Disjoint (climb S (V.keep I) n) (climb S (V.pick I) n) := by
  refine disjoint_left.mpr fun X hx hy => ?_
  exact disjoint_left.mp (V.keep_disjoint_pick I)
    (climb_seed hg hr.keep hx).2 (climb_seed hg hr.pick hy).2

lemma flag_false (V : Pool b) (I : Span) :
    ∀ X ∈ V.keep I, decide (Tree.Target I X) = false :=
  fun _ h => decide_eq_false (mem_keep.mp h).2

lemma flag_true (V : Pool b) (I : Span) :
    ∀ X ∈ V.pick I, decide (Tree.Target I X) = true :=
  fun _ h => decide_eq_true (mem_pick.mp h).2

lemma climb_symmetry (hd : Prepared d W T K Q) (hg : S.Generator I) (hr : V.Ready I)
    (hs : S.Skew d F ω) (hv : V.Hermitian d F ω) (n : ℕ) :
    (climb S V n).Hermitian d F ω := by
  rw [climb_split S V I n]
  exact (climb_hermitian hd hg hr.keep (flag_false V I) hs (hv.keep I) n).union
    (climb_hermitian hd hg hr.pick (flag_true V I) hs (hv.pick I) n)
    (climb_disjoint hg hr n)

lemma climb_formula (hd : Prepared d W T K Q) (hg : S.Generator I) (hr : V.Ready I) (n : ℕ) :
    (climb S V (n+1)).op d F ω =
      Tree.coeff false (n+1) • iterAd (S.op d F ω) ((V.keep I).op d F ω) (n+1) +
      Tree.coeff true (n+1) • iterAd (S.op d F ω) ((V.pick I).op d F ω) (n+1) := by
  rw [climb_split S V I (n+1),op_union (climb_disjoint hg hr _),
    climb_op hd hg hr.keep (flag_false V I),climb_op hd hg hr.pick (flag_true V I)]
  simp

/-- Every positive power, truncated at order n. -/
def additions (S V : Pool b) (n : ℕ) : Pool b :=
  (range n).biUnion fun k => climb S V (k+1)

/-- New interaction, including the terms carried to the next rotation. -/
def advance (S V : Pool b) (I : Span) (n : ℕ) : Pool b := V.keep I ∪ additions S V n

lemma additions_disjoint (hg : S.Generator I) (hr : V.Ready I) (n : ℕ) :
    (↑(range n) : Set ℕ).PairwiseDisjoint (fun k => climb S V (k+1)) := by
  intro i _ j _ hne
  refine disjoint_left.mpr fun X hx hy => ?_
  exact hne (Nat.succ.inj ((climb_seed hg hr hx).1.symm.trans (climb_seed hg hr hy).1))

lemma advance_disjoint (hg : S.Generator I) (hr : V.Ready I) (n : ℕ) :
    Disjoint (V.keep I) (additions S V n) := by
  refine disjoint_left.mpr fun X hx hy => ?_
  obtain ⟨k,_,hk⟩ := mem_biUnion.mp hy
  exact hr.fresh X (mem_keep.mp hx).1 (climb_longer hg hk).2

lemma advance_op (hd : Prepared d W T K Q) (hg : S.Generator I) (hr : V.Ready I) (n : ℕ) :
    (advance S V I n).op d F ω =
      polynomial (S.op d F ω) ((V.pick I).op d F ω) ((V.keep I).op d F ω) n := by
  rw [advance,op_union (advance_disjoint hg hr n),polynomial]
  congr 1
  rw [op,additions,sum_biUnion (additions_disjoint hg hr n)]
  exact sum_congr rfl fun k _ => climb_formula hd hg hr k

lemma advance_hermitian (hd : Prepared d W T K Q) (hg : S.Generator I) (hr : V.Ready I)
    (hs : S.Skew d F ω) (hv : V.Hermitian d F ω) (n : ℕ) :
    (advance S V I n).Hermitian d F ω := by
  refine (hv.keep I).union ?_ (advance_disjoint hg hr n)
  intro f
  rw [weighted,additions,sum_biUnion (additions_disjoint hg hr n),star_sum]
  exact sum_congr rfl fun k _ => climb_symmetry hd hg hr hs hv (k+1) f

lemma advance_cases (hg : S.Generator I) (hr : V.Ready I)
    (hx : X ∈ advance S V I n) :
    X ∈ V.keep I ∨
      (X.Valid ∧ X.isInv = false ∧ I.len < X.span.len ∧ X.step = I) := by
  rcases mem_union.mp hx with h|h
  · exact .inl h
  obtain ⟨k,_,hk⟩ := mem_biUnion.mp h
  have hh := hr.toInputs.climb hg (k+1)
  exact .inr ⟨hh.valid X hk,hh.ordinary X hk,climb_longer hg hk⟩

lemma advance_inputs (hg : S.Generator I) (hr : V.Ready I) (n : ℕ) :
    (advance S V I n).Inputs I := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro X hx
    exact (advance_cases hg hr hx).elim (hr.keep.valid X) (fun h => h.1)
  · intro X hx
    exact (advance_cases hg hr hx).elim (hr.keep.ordinary X) (fun h => h.2.1)
  · intro X hx
    exact (advance_cases hg hr hx).elim (hr.keep.length X) (fun h => h.2.2.1.le)
  · intro X hx
    exact (advance_cases hg hr hx).elim (hr.keep.order X)
      (fun h => by rw [h.2.2.2]; exact Span.Precedes.refl _)
  · intro X hx
    exact (advance_cases hg hr hx).elim (hr.keep.prior X)
      (fun h => by rw [h.2.2.2]; exact h.2.2.1)

end Mbl.Heisenberg.Rotation.Pool
