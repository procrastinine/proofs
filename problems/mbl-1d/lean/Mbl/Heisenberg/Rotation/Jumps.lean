module

public import Mbl.Heisenberg.Rotation.Denominators
public import Mbl.Heisenberg.Rotation.Packets

/-!
# Numerators of the backward differences

Increasing an endpoint adds exactly the terms that reach that
endpoint. No diagonal term from a shorter scale can reach both ends
of the starting collar. Thus at an interior rectangle the mixed
difference of the energy gap itself vanishes.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation.Pool

open Finset
open scoped Classical

variable {b : Grid} {I J : Span} {a : Pool b} {d : Data b}
  {W T K Q : ℝ} {δ : Config b.volume}

/-- Earlier diagonal terms in the rectangle that meet the principal interval. -/
def near (a : Pool b) (I J : Span) : Pool b :=
  a.filter fun Y => Y.span.len < I.len ∧ Y.span.Within J ∧ Y.span.Meets I

@[simp] lemma mem_near {Y : Tree b} :
    Y ∈ a.near I J ↔ Y ∈ a ∧ Y.span.len < I.len ∧ Y.span.Within J ∧ Y.span.Meets I := mem_filter

def change (d : Data b) (F : Corrections b) (ω : Sample)
    (s t : Config b.volume) (Y : Tree b) : ℝ :=
  (Y.scalar d F ω s).re - (Y.scalar d F ω t).re

def jump (a : Pool b) (I J : Span) (z : ℤ) (d : Data b) (F : Corrections b)
    (ω : Sample) (s t : Config b.volume) :=
  ∑ Y ∈ a.hits I J z, change d F ω s t Y

lemma gap_near (hd : Prepared d W T K Q) (ha : a.Auxiliary)
    (hδ : active b δ ⊆ I.cells) (J : Span) (ω : Sample) (s : Config b.volume) :
    localGap d (a.corrections d) ω I.len s (xor s δ) J = d.gap s (xor s δ) ω +
      ∑ Y ∈ a.near I J, change d (a.corrections d) ω s (xor s δ) Y := by
  let L := (Span.shorter b J I.len).filter fun P => P.Meets I
  have hmap (Y : Tree b) (hY : Y ∈ a.near I J) : Y.span ∈ L := by
    obtain ⟨hy,hl,hi,hm⟩ := mem_near.mp hY
    exact mem_filter.mpr ⟨Span.mem_shorter.mpr ⟨(ha.valid Y hy).span,hl,hi⟩,hm⟩
  rw [localGap,← sum_fiberwise_of_maps_to hmap]
  congr 1
  let g (P : Span) := a.corrections d P ω s - a.corrections d P ω (xor s δ)
  have he : ∑ P ∈ L, g P = ∑ P ∈ Span.shorter b J I.len, g P := by
    refine sum_subset (filter_subset _ _) fun P hp hn => ?_
    exact disjoint_delta (ha.local_corrections hd) (Span.mem_shorter.mp hp).1 hδ
      (fun h => hn (mem_filter.mpr ⟨hp,h⟩)) ω s
  refine he.symm.trans (sum_congr rfl ?_)
  intro P hp
  obtain ⟨hp,hm⟩ := mem_filter.mp hp
  obtain ⟨hv,hl,hi⟩ := Span.mem_shorter.mp hp
  have hh : ((a.near I J).filter fun Y => Y.span = P) = a.part P := by
    ext Y
    simp only [mem_filter,mem_near,mem_part]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · rintro ⟨hy,rfl⟩
      exact ⟨⟨hy,hl,hi,hm⟩,rfl⟩
  rw [hh]
  unfold g
  rw [ha.formula d hv,ha.formula d hv,← sum_sub_distrib]
  rfl

private lemma near_sum_left (ha : a.Auxiliary) (I J : Span) (f : Tree b → ℝ) :
    ∑ Y ∈ a.near I J, f Y =
      (∑ Y ∈ a.hits I J J.lo, f Y) + ∑ Y ∈ a.near I (J.corner true false), f Y := by
  let S := a.near I J
  let p := fun Y : Tree b => J.lo ∈ Y.span.cells
  have h₁ : S.filter p = a.hits I J J.lo := by
    ext Y
    simp only [S,p,mem_filter,mem_near,mem_hits]
    tauto
  have h₂ : (S.filter fun Y => ¬p Y) = a.near I (J.corner true false) := by
    ext Y
    simp only [S,p,mem_filter,mem_near]
    by_cases hy : Y ∈ a
    · have h := (ha.valid Y hy).span.2.1
      simp only [hy,true_and,Span.Within,Span.Meets,Span.mem_cells,Span.corner,ite_true,
        Bool.false_eq_true,ite_false]
      omega
    simp [hy]
  rw [← h₁,← h₂,sum_filter_add_sum_filter_not]

private lemma near_sum_right (ha : a.Auxiliary) (I J : Span) (f : Tree b → ℝ) :
    ∑ Y ∈ a.near I J, f Y =
      (∑ Y ∈ a.hits I J J.hi, f Y) + ∑ Y ∈ a.near I (J.corner false true), f Y := by
  let S := a.near I J
  let p := fun Y : Tree b => J.hi ∈ Y.span.cells
  have h₁ : S.filter p = a.hits I J J.hi := by
    ext Y
    simp only [S,p,mem_filter,mem_near,mem_hits]
    tauto
  have h₂ : (S.filter fun Y => ¬p Y) = a.near I (J.corner false true) := by
    ext Y
    simp only [S,p,mem_filter,mem_near]
    by_cases hy : Y ∈ a
    · have h := (ha.valid Y hy).span.2.1
      simp only [hy,true_and,Span.Within,Span.Meets,Span.mem_cells,Span.corner,ite_true,
        Bool.false_eq_true,ite_false]
      omega
    simp [hy]
  rw [← h₁,← h₂,sum_filter_add_sum_filter_not]

lemma gap_left (hd : Prepared d W T K Q) (ha : a.Auxiliary)
    (hδ : active b δ ⊆ I.cells) (J : Span) (ω : Sample) (s : Config b.volume) :
    localGap d (a.corrections d) ω I.len s (xor s δ) J -
      localGap d (a.corrections d) ω I.len s (xor s δ) (J.corner true false) =
      a.jump I J J.lo d (a.corrections d) ω s (xor s δ) := by
  rw [gap_near hd ha hδ,gap_near hd ha hδ,near_sum_left ha I J,jump]
  ring

lemma gap_right (hd : Prepared d W T K Q) (ha : a.Auxiliary)
    (hδ : active b δ ⊆ I.cells) (J : Span) (ω : Sample) (s : Config b.volume) :
    localGap d (a.corrections d) ω I.len s (xor s δ) J -
      localGap d (a.corrections d) ω I.len s (xor s δ) (J.corner false true) =
      a.jump I J J.hi d (a.corrections d) ω s (xor s δ) := by
  rw [gap_near hd ha hδ,gap_near hd ha hδ,near_sum_right ha I J,jump]
  ring

lemma hits_trim_right (a : Pool b) (h : I.Within J) :
    a.hits I J J.lo = a.hits I (J.corner false true) (J.corner false true).lo := by
  ext Y
  by_cases hl : Y.span.len < I.len
  · have hw := hl.trans_le h.length
    simp only [mem_hits,Span.Within,Span.mem_cells,Span.corner,ite_true,
      Bool.false_eq_true,ite_false,hl,true_and]
    unfold Span.len at hw
    refine and_congr_right fun _ => ?_
    unfold Span.Meets
    omega
  simp [hl]

lemma gap_mixed (hd : Prepared d W T K Q) (ha : a.Auxiliary)
    (hδ : active b δ ⊆ I.cells) (h : I.Within J) (ω : Sample) (s : Config b.volume) :
    localGap d (a.corrections d) ω I.len s (xor s δ) J -
      localGap d (a.corrections d) ω I.len s (xor s δ) (J.corner true false) =
    localGap d (a.corrections d) ω I.len s (xor s δ) (J.corner false true) -
      localGap d (a.corrections d) ω I.len s (xor s δ) (J.corner true true) := by
  have he : J.corner true true = (J.corner false true).corner true false := by
    simp [Span.corner]
  rw [he,gap_left hd ha hδ,gap_left hd ha hδ,jump,jump,hits_trim_right a h]

end Mbl.Heisenberg.Rotation.Pool
