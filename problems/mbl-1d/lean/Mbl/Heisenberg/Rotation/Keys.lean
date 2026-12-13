module

public import Mbl.Heisenberg.Rotation.Span

/-!
# Admissible energy differences

A comparison at scale r changes labels in an interval of r cells, and
the rectangle used to compute it contains the bare interaction collar.
For ordered lists of comparisons, each new transition reaches beyond
the rectangles already visited.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation.Key

open Finset

variable {b : Grid} {g h : Key b}

/-- Both strings use the same fixed extension outside the rectangle. -/
structure Valid (g : Key b) : Prop where
  interval : g.span.Valid b
  source : mask (g.span.sites b) g.s = g.s
  target : mask (g.span.sites b) g.t = g.t
  changed : g.change.Nonempty
  shape : ∃ I : Span, I.Valid b ∧ I.len = g.r ∧
    (I.base b).Within g.span ∧ g.span.Within (I.outer b) ∧ g.change ⊆ I.cells

def Rightward (g h : Key b) : Prop := ∃ y ∈ h.change, g.span.hi + 10*R+10 < y

def Leftward (g h : Key b) : Prop := ∃ y ∈ h.change, y + 10*R+10 < g.span.lo

def Ordered (u : List (Key b)) : Prop :=
  u.Pairwise Rightward ∨ u.Pairwise Leftward

lemma mem_change {j : ℤ} :
    j ∈ g.change ↔ ∃ i : ↥b.volume, g.s i ≠ g.t i ∧ b.cell i.val = j := by
  rw [change,mem_active]
  refine exists_congr fun i => and_congr_left fun _ => ?_
  unfold xor
  cases g.s i <;> cases g.t i <;> decide

lemma Valid.change_subset (h : g.Valid) : g.change ⊆ g.span.cells := by
  obtain ⟨I,hI,_,hi,_,hsub⟩ := h.shape
  exact hsub.trans (((hI.within_expand (2*R)).trans hi).cells_subset)

lemma Valid.positive (h : g.Valid) : 1 ≤ g.r := by
  obtain ⟨_,hi,he,_⟩ := h.shape
  exact he ▸ hi.len_pos

lemma Valid.scale (h : g.Valid) : g.r ≤ g.span.len := by
  obtain ⟨I,hI,he,hi,_⟩ := h.shape
  rw [← he, ← Span.cells_card, ← Span.cells_card]
  exact card_le_card (((hI.within_expand (2*R)).trans hi).cells_subset)

lemma Valid.width (h : g.Valid) : g.span.len ≤ 3*g.r + 4*R := by
  obtain ⟨I,hI,he,_,hi,_⟩ := h.shape
  rw [← he]
  simp only [Span.Within,Span.outer,Span.expand] at hi
  unfold Span.len at *
  omega

lemma mask_idem (S : Finset ℤ) (x : Config b.volume) :
    mask S (mask S x) = mask S x := by
  funext i
  by_cases hi : i.val ∈ S <;> simp [mask,hi]

lemma transition_change {I : Span} {δ : Config b.volume}
    (hδ : active b δ ⊆ I.cells) (r : ℕ) (s : Config b.volume) :
    (transition b r I s δ).change = active b δ := by
  have he : xor (mask (I.sites b) s) (mask (I.sites b) (xor s δ)) = δ := by
    funext i
    by_cases h : i.val ∈ I.sites b
    · simp [mask,h,xor]
    · have hz : δ i = false := by
        by_contra! hn
        have ht : δ i = true := by simpa using hn
        have hmem := hδ (mem_active.mpr ⟨i,ht,rfl⟩)
        exact h (Span.mem_sites.mpr ⟨i.property,Span.mem_cells.mp hmem⟩)
      simp [mask,h,hz,xor]
  rw [transition,change]
  exact congrArg (active b) he

theorem transition_valid {I J : Span} {δ : Config b.volume}
    (hI : I.Valid b) (hJ : J.Valid b) (hlo : (I.base b).Within J)
    (hhi : J.Within (I.outer b)) (hn : (active b δ).Nonempty)
    (hδ : active b δ ⊆ I.cells) (s : Config b.volume) :
    (transition b I.len J s δ).Valid := by
  have h := transition_change (hδ.trans (((hI.within_expand (2*R)).trans hlo).cells_subset)) I.len s
  exact ⟨hJ,mask_idem _ _,mask_idem _ _,h.symm ▸ hn,I,hI,rfl,hlo,hhi,h.symm ▸ hδ⟩

end Mbl.Heisenberg.Rotation.Key

