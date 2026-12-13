module

public import Mbl.Heisenberg.Rotation.Matrix

/-!
# Sums with a prescribed assigned interval

Hermiticity and skew-Hermiticity are maintained separately on each
assigned interval. Equivalently they are preserved by every real
weight depending only on this interval. The weighted formulation
makes the commutator calculation linear in each child.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation.Pool

open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator

variable {b : Grid} {I : Span} {d : Data b} {F : Corrections b}
  {ω : Sample} {S U V : Pool b} {X : Tree b}

def weighted (d : Data b) (F : Corrections b) (ω : Sample) (f : Span → ℝ) (S : Pool b) :=
  ∑ X ∈ S, f X.span • X.op d F ω

def Hermitian (d : Data b) (F : Corrections b) (ω : Sample) (S : Pool b) : Prop :=
  ∀ f, star (S.weighted d F ω f) = S.weighted d F ω f

def Skew (d : Data b) (F : Corrections b) (ω : Sample) (S : Pool b) : Prop :=
  ∀ f, star (S.weighted d F ω f) = -S.weighted d F ω f

lemma weighted_one (S : Pool b) (d : Data b) (F : Corrections b) (ω : Sample) :
    S.weighted d F ω (fun _ => 1) = S.op d F ω := by simp [weighted,op]

lemma Hermitian.op (he : S.Hermitian d F ω) : IsSelfAdjoint (S.op d F ω) :=
  by simpa only [IsSelfAdjoint,weighted_one] using he (fun _ => 1)

lemma Skew.op (he : S.Skew d F ω) : star (S.op d F ω) = -S.op d F ω :=
  by simpa only [weighted_one] using he (fun _ => 1)

lemma op_union (h : Disjoint S U) : (S ∪ U).op d F ω = S.op d F ω + U.op d F ω :=
  Finset.sum_union h

lemma weighted_union (h : Disjoint S U) (f : Span → ℝ) :
    (S ∪ U).weighted d F ω f = S.weighted d F ω f + U.weighted d F ω f :=
  Finset.sum_union h

lemma Hermitian.union (he : S.Hermitian d F ω) (he' : U.Hermitian d F ω) (hd : Disjoint S U) :
    (S ∪ U).Hermitian d F ω := by
  intro f
  rw [weighted_union hd,star_add,he f,he' f]

lemma Hermitian.filter (he : S.Hermitian d F ω) (p : Span → Prop) [DecidablePred p] :
    Hermitian d F ω (S.filter (fun X => p X.span)) := by
  intro f
  have hh : weighted d F ω f (S.filter (fun X => p X.span)) =
      S.weighted d F ω (fun J => if p J then f J else 0) := by
    unfold weighted
    rw [sum_filter]
    refine sum_congr rfl fun X _ => ?_
    by_cases h : p X.span <;> simp [h]
  rw [hh,he]

lemma Hermitian.part (he : S.Hermitian d F ω) (I : Span) :
    (S.part I).Hermitian d F ω := he.filter (fun J => J = I)

lemma weighted_part (S : Pool b) (I : Span) (f : Span → ℝ) :
    (S.part I).weighted d F ω f = f I • (S.part I).op d F ω := by
  rw [op,weighted,Finset.smul_sum]
  exact sum_congr rfl (fun X hX => by rw [(mem_part.mp hX).2])

lemma op_partition (S : Pool b) {L : Finset Span} (hl : ∀ X ∈ S, X.span ∈ L) :
    S.op d F ω = ∑ J ∈ L, (S.part J).op d F ω :=
  (sum_fiberwise_of_maps_to hl _).symm

lemma weighted_partition (S : Pool b) {L : Finset Span} (hl : ∀ X ∈ S, X.span ∈ L)
    (f : Span → ℝ) : S.weighted d F ω f = ∑ J ∈ L, f J • (S.part J).op d F ω := by
  simp_rw [← weighted_part]
  exact (sum_fiberwise_of_maps_to hl _).symm

lemma weighted_partition_all (S : Pool b) (hv : ∀ X ∈ S, X.Valid) (f : Span → ℝ) :
    S.weighted d F ω f = ∑ J ∈ Span.all b, f J • (S.part J).op d F ω :=
  weighted_partition S (fun X hX => Span.mem_all.mpr (hv X hX).span) f

lemma hermitian_of_parts (hv : ∀ X ∈ S, X.Valid)
    (hs : ∀ I, I.Valid b → IsSelfAdjoint ((S.part I).op d F ω)) :
    S.Hermitian d F ω := by
  intro f
  rw [weighted_partition_all S hv,star_sum]
  refine sum_congr rfl fun I hi => ?_
  rw [star_smul,star_trivial,show star _ = _ from hs I (Span.mem_all.mp hi)]

lemma skew_of_parts (hv : ∀ X ∈ S, X.Valid)
    (hs : ∀ I, I.Valid b → star ((S.part I).op d F ω) = -(S.part I).op d F ω) :
    S.Skew d F ω := by
  intro f
  rw [weighted_partition_all S hv,star_sum,← sum_neg_distrib]
  refine sum_congr rfl fun I hi => ?_
  rw [star_smul,star_trivial,hs I (Span.mem_all.mp hi),smul_neg]

/-- Off-diagonal part to be removed by the rotation at I. -/
def pick (S : Pool b) (I : Span) : Pool b := S.filter (Tree.Target I)

/-- All terms left unchanged by the linear cancellation at I. -/
def keep (S : Pool b) (I : Span) : Pool b := S.filter fun X => ¬ Tree.Target I X

@[simp] lemma mem_pick : X ∈ S.pick I ↔ X ∈ S ∧ Tree.Target I X := mem_filter
@[simp] lemma mem_keep : X ∈ S.keep I ↔ X ∈ S ∧ ¬Tree.Target I X := mem_filter

lemma keep_disjoint_pick (S : Pool b) (I : Span) : Disjoint (S.keep I) (S.pick I) := by
  simp only [disjoint_left,mem_keep,mem_pick]
  tauto

lemma op_split (S : Pool b) (I : Span) :
    S.op d F ω = (S.pick I).op d F ω + (S.keep I).op d F ω :=
  (sum_filter_add_sum_filter_not S (Tree.Target I) _).symm

lemma weighted_split (S : Pool b) (I : Span) (f : Span → ℝ) :
    S.weighted d F ω f = (S.pick I).weighted d F ω f + (S.keep I).weighted d F ω f :=
  (sum_filter_add_sum_filter_not S (Tree.Target I) _).symm

lemma weighted_pick_apply (S : Pool b) (I : Span) (f : Span → ℝ) (s t : Config b.volume) :
    (S.pick I).weighted d F ω f s t =
      if s = t then 0 else (S.part I).weighted d F ω f s t := by
  rw [pick,part,weighted,weighted,sum_filter,sum_filter,Matrix.sum_apply,Matrix.sum_apply]
  split
  next he =>
    subst t
    apply sum_eq_zero
    intro X _
    by_cases ht : Tree.Target I X
    · have hn : xor s X.shift ≠ s := by
        intro h
        rw [xor_eq_iff,xor_self] at h
        exact (active_empty_iff X.shift).mpr h ht.2
      simp [ht,Tree.op_apply,hn]
    simp [ht]
  next he =>
    refine sum_congr rfl fun X _ => ?_
    by_cases ha : (active b X.shift).Nonempty
    · simp only [Tree.Target,ha,and_true]
    have hz := (active_empty_iff _).mp ha
    split_ifs <;> simp [Tree.op_apply,hz,he]

lemma Hermitian.pick (he : S.Hermitian d F ω) (I : Span) :
    (S.pick I).Hermitian d F ω := by
  intro f
  have hl := he.part I f
  ext s t
  have he' : star ((S.part I).weighted d F ω f t s) =
      (S.part I).weighted d F ω f s t := by
    rw [← Matrix.star_apply,hl]
  rw [Matrix.star_apply,weighted_pick_apply,weighted_pick_apply]
  by_cases h : s = t
  · simp [h]
  simp only [ite_eq_right h,ite_eq_right (Ne.symm h),he']

lemma Hermitian.keep (he : S.Hermitian d F ω) (I : Span) :
    (S.keep I).Hermitian d F ω := by
  intro f
  have hh := he f
  rw [weighted_split S I,star_add,he.pick I f] at hh
  exact add_left_cancel hh

lemma Hermitian.empty (d : Data b) (F : Corrections b) (ω : Sample) :
    (∅ : Pool b).Hermitian d F ω := by intro f; simp [weighted]

end Mbl.Heisenberg.Rotation.Pool
