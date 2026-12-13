module

public import Mbl.Heisenberg.Rotation.Power
public import Mbl.Heisenberg.Rotation.Panels

/-!
# The inverse terms at a given rectangle

An edge increment uses one auxiliary diagonal term reaching its newly
added endpoint. An interior increment uses one term at either end.
The principal child and the output interval can both be recovered
from the tree. In particular the unions used below are disjoint.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation

open Finset
open scoped Classical

variable {b : Grid} {I J : Span} {X Y Z : Tree b} {a a' U V : Pool b}

def Tree.source : Tree b → Tree b
  | inv0 X .. | inv1 X .. | inv2 X .. => X
  | X => X

namespace Pool

def hits (a : Pool b) (I J : Span) (z : ℤ) : Pool b :=
  a.filter fun Y => Y.span.len < I.len ∧ Y.span.Within J ∧ Y.span.Meets I ∧ z ∈ Y.span.cells

@[simp] lemma mem_hits {z : ℤ} :
    Y ∈ a.hits I J z ↔ Y ∈ a ∧ Y.span.len < I.len ∧ Y.span.Within J ∧
      Y.span.Meets I ∧ z ∈ Y.span.cells := mem_filter

def packet (a : Pool b) (I J : Span) (X : Tree b) : Pool b :=
  match Span.mode b I J with
  | .plain => {Tree.inv0 X J false false}
  | .edge => (a.hits I J (Span.endpoint b I J) ×ˢ univ).image
    fun z => Tree.inv1 X z.1 J false false z.2
  | .mixed => ((a.hits I J J.lo ×ˢ univ) ×ˢ (a.hits I J J.hi ×ˢ univ)).image
    fun z => Tree.inv2 X z.1.1 z.2.1 J false false z.1.2 z.2.2

def layer (a : Pool b) (I J : Span) (U : Pool b) : Pool b :=
  U.biUnion (a.packet I J)

def generators (a : Pool b) (I : Span) (U : Pool b) : Pool b :=
  (Span.panels b I).biUnion fun J => a.layer I J U

lemma packet_info (h : Y ∈ a.packet I J X) :
    Y.source = X ∧ Y.span = J ∧ Y.isInv = true ∧ Y.principal = X.span := by
  unfold packet at h
  split at h
  · rw [mem_singleton] at h
    subst Y
    exact ⟨rfl,rfl,rfl,rfl⟩
  · obtain ⟨_,_,rfl⟩ := mem_image.mp h
    exact ⟨rfl,rfl,rfl,rfl⟩
  · obtain ⟨_,_,rfl⟩ := mem_image.mp h
    exact ⟨rfl,rfl,rfl,rfl⟩

lemma layer_span (h : Y ∈ a.layer I J U) : Y.span = J := by
  obtain ⟨_,_,hh⟩ := mem_biUnion.mp h
  exact (packet_info hh).2.1

lemma packets_disjoint (a : Pool b) (I J : Span) (U : Pool b) :
    (↑U : Set (Tree b)).PairwiseDisjoint (a.packet I J) := by
  intro X _ Y _ he
  exact disjoint_left.mpr fun _ hx hy =>
    he ((packet_info hx).1.symm.trans (packet_info hy).1)

lemma layers_disjoint (a : Pool b) (I : Span) (U : Pool b) :
    (↑(Span.panels b I) : Set Span).PairwiseDisjoint (fun J => a.layer I J U) := by
  intro J _ L _ he
  exact disjoint_left.mpr fun _ hj hl => he ((layer_span hj).symm.trans (layer_span hl))

lemma hits_aux (ha : a.Auxiliary) (hx : X.span = I) {z : ℤ} (h : Y ∈ a.hits I J z) :
    Y.Valid ∧ Y.Aux X J := by
  obtain ⟨hy,hl,hi,hm,_⟩ := mem_hits.mp h
  exact ⟨ha.valid _ hy,ha.ordinary _ hy,ha.diagonal _ hy,by rwa [hx],hi,by rwa [hx]⟩

lemma edge_cover (hi : I.Valid b) (hj : J ∈ Span.panels b I) (hm : Span.mode b I J = Mode.edge)
    (h : Y ∈ a.hits I J (Span.endpoint b I J)) :
    J.cells ⊆ (I.base b).cells ∪ Y.span.cells := by
  obtain ⟨_,_,_,hY,hz⟩ := mem_hits.mp h
  have hb := hi.within_expand (2*R)
  change I.Within (I.base b) at hb
  have hh := (Span.mem_panels.mp hj).1
  intro z hJ
  rw [mem_union,Span.mem_cells,Span.mem_cells]
  rw [Span.mem_cells] at hz hJ
  unfold Span.Within at hb hh
  unfold Span.Meets at hY
  rcases Span.edge_sides hm with he|he <;> unfold Span.endpoint at hz <;> split at hz <;> omega

lemma mixed_cover (hi : I.Valid b) (hy : Y ∈ a.hits I J J.lo)
    (hz : Z ∈ a.hits I J J.hi) :
    J.cells ⊆ (I.base b).cells ∪ Y.span.cells ∪ Z.span.cells := by
  obtain ⟨_,_,_,hY,hl⟩ := mem_hits.mp hy
  obtain ⟨_,_,_,hZ,hr⟩ := mem_hits.mp hz
  have hb : I.Within (I.base b) := hi.within_expand (2*R)
  intro z hJ
  simp only [mem_union,Span.mem_cells,Span.Within,Span.Meets] at *
  omega

lemma packet_valid (ha : a.Auxiliary) (hr : V.Ready I) (hx : X ∈ V.pick I)
    (hj : J ∈ Span.panels b I) (hy : Y ∈ a.packet I J X) : Y.Valid := by
  obtain ⟨hx,he,hc⟩ := mem_pick.mp hx
  have hv := hr.valid X hx
  have hi : I.Valid b := he ▸ hv.span
  have hm : X.Main J false false := by
    obtain ⟨hl,hg⟩ := Span.mem_panels.mp hj
    refine ⟨hr.ordinary X hx,hc,hr.prior X hx,?_,by rwa [he]⟩
    simpa [he,Span.corner] using hl
  unfold packet at hy
  split at hy
  next hp =>
    rw [mem_singleton] at hy
    subst Y
    exact .inv0 hv hm (by rw [he]; exact Span.plain_eq hj hp)
  next hp =>
    obtain ⟨⟨Z,t⟩,hz,rfl⟩ := mem_image.mp hy
    have hh := (mem_product.mp hz).1
    obtain ⟨hz,ha'⟩ := hits_aux ha he hh
    exact .inv1 hv hm hz ha' (by rw [he]; exact edge_cover hi hj hp hh)
  next hp =>
    obtain ⟨⟨⟨Z,t⟩,⟨L,u⟩⟩,hz,rfl⟩ := mem_image.mp hy
    have hl := (mem_product.mp (mem_product.mp hz).1).1
    have hL := (mem_product.mp (mem_product.mp hz).2).1
    obtain ⟨hz,ha'⟩ := hits_aux ha he hl
    obtain ⟨hv',ha''⟩ := hits_aux ha he hL
    exact .inv2 hv hm hz ha' hv' ha'' (by rw [he]; exact mixed_cover hi hl hL)

lemma generator_info (ha : a.Auxiliary) (hr : V.Ready I) (hi : I.Valid b) (hl : I.len < b.n)
    (hy : Y ∈ a.generators I (V.pick I)) :
    Y.Valid ∧ Y.isInv = true ∧ Y.principal = I ∧ I.len < Y.span.len ∧ Y.span.Within (I.outer b) := by
  obtain ⟨J,hj,hu⟩ := mem_biUnion.mp hy
  obtain ⟨X,hx,hh⟩ := mem_biUnion.mp hu
  obtain ⟨_,he,hg,hp⟩ := packet_info hh
  exact ⟨packet_valid ha hr hx hj hh,hg,hp.trans (mem_pick.mp hx).2.1,
    by rw [he]; exact hi.panel_longer hl hj,
    by rw [he]; exact (Span.mem_panels.mp hj).2⟩

lemma generator (ha : a.Auxiliary) (hr : V.Ready I) (hi : I.Valid b) (hl : I.len < b.n) :
    (a.generators I (V.pick I)).Generator I := by
  have h (X : Tree b) (hX : X ∈ a.generators I (V.pick I)) := generator_info ha hr hi hl hX
  exact ⟨fun _ hx => (h _ hx).1,fun _ hx => (h _ hx).2.1,fun _ hx => (h _ hx).2.2.1,
    fun _ hx => (h _ hx).2.2.2.1,fun _ hx => (h _ hx).2.2.2.2⟩

lemma generators_congr (he : ∀ X : Tree b, X.span.len < I.len → (X ∈ a ↔ X ∈ a'))
    (U : Pool b) : a.generators I U = a'.generators I U := by
  have hh (J : Span) (z : ℤ) : a.hits I J z = a'.hits I J z := by
    ext X
    by_cases hl : X.span.len < I.len
    · simp [hl,he X hl]
    · simp [hl]
  have hp (J : Span) : a.packet I J = a'.packet I J := by
    funext X
    simp only [packet,hh]
  simp only [generators,layer,hp]

end Pool

end Mbl.Heisenberg.Rotation
