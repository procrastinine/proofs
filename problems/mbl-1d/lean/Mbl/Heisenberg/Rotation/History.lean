module

public import Mbl.Heisenberg.Rotation.Initial
public import Mbl.Heisenberg.Rotation.Frozen
public import Mbl.Heisenberg.Rotation.Advance
public import Mbl.Heisenberg.Rotation.Packets

/-!
# Rotations in order of length

The rotation order is determined by the cell geometry alone. Each
step chooses the first unvisited interval of the current length in
residue order and then in order of the left endpoint. At the end
of the scale all surviving terms of this length have zero shift and
are transferred to the diagonal.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation

open Finset
open scoped Classical

variable {b : Grid} {I J : Span} {r : ℕ} {a V : Pool b} {M L : Finset Span}

/-- The indices are the current scale, the diagonal terms, the remaining
interaction, and the intervals already processed. -/
inductive History (b : Grid) : ℕ → Pool b → Pool b → Finset Span → Prop
  | initial : History b 1 ∅ (Pool.initial b) ∅
  | turn {r : ℕ} {a V : Pool b} {M : Finset Span} {I : Span}
      (h : History b r a V M) (hi : I.Valid b) (he : I.len = r)
      (hl : r < b.n) (hn : I ∉ M) (hr : V.Ready I) :
      History b r a (Pool.advance (a.generators I (V.pick I)) V I b.n) (insert I M)
  | close {r : ℕ} {a V : Pool b} {M : Finset Span}
      (h : History b r a V M) (ha : ∀ X ∈ a, X.span.len < r) (hv : ∀ X ∈ V, X.Valid) :
      History b (r+1) (a ∪ V.frozen r) (V.rest r) M

lemma History.visited (h : History b r a V M) : M ⊆ Span.all b := by
  induction h with
  | initial => exact empty_subset _
  | turn _ hi _ _ _ _ ih => exact insert_subset (Span.mem_all.mpr hi) ih
  | close _ _ _ ih => exact ih

/-- Induction conditions during a scale, with L the intervals yet to visit. -/
structure Frame (b : Grid) (r : ℕ) (a V : Pool b) (M L : Finset Span) : Prop where
  history : History b r a V M
  auxiliary : a.Auxiliary
  shorter : ∀ X ∈ a, X.span.len < r
  valid : ∀ X ∈ V, X.Valid
  ordinary : ∀ X ∈ V, X.isInv = false
  length : ∀ X ∈ V, r ≤ X.span.len
  prior : ∀ X ∈ V, X.step.len < X.span.len
  upper : ∀ X ∈ V, X.step.len ≤ r
  pending : ∀ X ∈ V, X.span.len = r → (active b X.shift).Nonempty → X.span ∈ L
  locations : L ⊆ Span.atLength b r
  fresh : ∀ I ∈ L, I ∉ M
  visited : ∀ I ∈ M, I.len ≤ r
  order : ∀ X ∈ V, ∀ I ∈ L, X.step.Precedes I ∧ X.step ≠ I

namespace Frame

lemma initial (b : Grid) : Frame b 1 ∅ (Pool.initial b) ∅ (Span.atLength b 1) := by
  have hx {X : Tree b} (hX : X ∈ Pool.initial b) := Pool.initial_valid hX
  refine ⟨.initial,Pool.empty_auxiliary _,by simp,fun _ h => (hx h).1,
    fun _ h => (hx h).2.1,fun _ h => (hx h).1.span.len_pos,?_,?_,?_,Subset.refl _,by simp,by simp,?_⟩
  · intro X h
    rw [(hx h).2.2]
    exact (hx h).1.span.len_pos
  · intro X h
    rw [(hx h).2.2]
    exact Nat.zero_le _
  · intro X h he _
    exact Span.mem_atLength.mpr ⟨(hx h).1.span,he⟩
  · intro X h I hi
    have he := (Span.mem_atLength.mp hi).2
    have hh := (hx h).2.2
    exact ⟨.inl (by omega),fun H => by rw [H] at hh; omega⟩

lemma ready (h : Frame b r a V M L) (hi : I ∈ L) : V.Ready I := by
  have he := (Span.mem_atLength.mp (h.locations hi)).2
  exact ⟨⟨h.valid,h.ordinary,fun X hx => by rw [he]; exact h.length X hx,
    fun X hx => (h.order X hx I hi).1,h.prior⟩,fun X hx => (h.order X hx I hi).2⟩

/-- The least residue, breaking ties by the integer left endpoint. -/
lemma first (h : Frame b r a V M L) (hne : L.Nonempty) :
    ∃ I ∈ L, ∀ J ∈ L, I.Precedes J := by
  obtain ⟨P,hp,hm⟩ := L.exists_min_image Span.residue hne
  let U := L.filter fun I => I.residue = P.residue
  obtain ⟨I,hi,hl⟩ := U.exists_min_image Span.lo ⟨P,mem_filter.mpr ⟨hp,rfl⟩⟩
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  refine ⟨I,hi,?_⟩
  intro J hj
  have h₁ := (Span.mem_atLength.mp (h.locations hi)).2
  have h₂ := (Span.mem_atLength.mp (h.locations hj)).2
  refine .inr ⟨h₁.trans h₂.symm,?_⟩
  rcases (hm J hj).eq_or_lt with he'|hlt
  · exact .inr ⟨he.trans he',hl J (mem_filter.mpr ⟨hj,he'.symm⟩)⟩
  exact .inl (he.trans_lt hlt)

lemma turn (h : Frame b r a V M L) (hl : r < b.n) (hi : I ∈ L)
    (ho : ∀ J ∈ L, I.Precedes J) :
    Frame b r a (Pool.advance (a.generators I (V.pick I)) V I b.n) (insert I M) (L.erase I) := by
  obtain ⟨hv,he⟩ := Span.mem_atLength.mp (h.locations hi)
  have hr := h.ready hi
  have hg := Pool.generator h.auxiliary hr hv (he.trans_lt hl)
  have hh := Pool.advance_inputs hg hr b.n
  refine ⟨h.history.turn hv he hl (h.fresh _ hi) hr,h.auxiliary,h.shorter,hh.valid,
    hh.ordinary,?_,hh.prior,?_,?_,(erase_subset _ _).trans h.locations,?_,?_,?_⟩
  · intro X hx
    rw [← he]
    exact hh.length X hx
  · intro X hx
    exact (hh.order X hx).le.trans_eq he
  · intro X hx hxlen ha
    rcases Pool.advance_cases hg hr hx with hk|hh
    · obtain ⟨hX,hn⟩ := Pool.mem_keep.mp hk
      exact mem_erase.mpr ⟨fun he => hn ⟨he,ha⟩,h.pending X hX hxlen ha⟩
    · have := hh.2.2.1
      omega
  · intro J hj
    obtain ⟨hne,hm⟩ := mem_erase.mp hj
    exact fun h' => (mem_insert.mp h').elim hne (h.fresh J hm)
  · intro J hj
    rcases mem_insert.mp hj with rfl | hm
    · exact he.le
    exact h.visited J hm
  intro X hx J hj
  obtain ⟨hne,hm⟩ := mem_erase.mp hj
  refine ⟨(hh.order X hx).trans (ho _ hm),?_⟩
  rcases Pool.advance_cases hg hr hx with hk|hg'
  · exact (h.order X (Pool.mem_keep.mp hk).1 J hm).2
  rw [hg'.2.2.2]
  exact Ne.symm hne

lemma finish (h : Frame b r a V M L) (hl : r < b.n) :
    ∃ V' M', Frame b r a V' M' ∅ := by
  induction L using Finset.strongInductionOn generalizing V M with
  | _ L ih =>
    rcases L.eq_empty_or_nonempty with rfl|hne
    · exact ⟨_,_,h⟩
    obtain ⟨I,hi,ho⟩ := h.first hne
    exact ih _ (erase_ssubset hi) (h.turn hl hi ho)

lemma close_auxiliary (h : Frame b r a V M ∅) : Pool.Auxiliary (a ∪ V.frozen r) := by
  constructor
  · intro X hx
    rcases mem_union.mp hx with ha|hf
    · exact h.auxiliary.valid _ ha
    exact h.valid X (Pool.mem_frozen.mp hf).1
  · intro X hx
    rcases mem_union.mp hx with ha|hf
    · exact h.auxiliary.ordinary _ ha
    exact h.ordinary X (Pool.mem_frozen.mp hf).1
  · intro X hx
    rcases mem_union.mp hx with ha|hf
    · exact h.auxiliary.diagonal _ ha
    obtain ⟨hv,he⟩ := Pool.mem_frozen.mp hf
    exact (active_empty_iff _).mp (fun hn => notMem_empty _ (h.pending X hv he hn))
  · intro X hx
    rcases mem_union.mp hx with ha|hf
    · exact h.auxiliary.earlier _ ha
    exact h.prior X (Pool.mem_frozen.mp hf).1

lemma close (h : Frame b r a V M ∅) :
    Frame b (r+1) (a ∪ V.frozen r) (V.rest r) M (Span.atLength b (r+1)) := by
  have hrest (X : Tree b) (hx : X ∈ V.rest r) := (Pool.mem_rest.mp hx).1
  refine ⟨h.history.close h.shorter h.valid,h.close_auxiliary,?_,
    fun X hx => h.valid X (hrest X hx),fun X hx => h.ordinary X (hrest X hx),?_,
    fun X hx => h.prior X (hrest X hx),fun X hx => (h.upper X (hrest X hx)).trans
      (Nat.le_succ _),?_,Subset.refl _,?_,fun I hi => (h.visited I hi).trans (Nat.le_succ _),?_⟩
  · intro X hx
    rcases mem_union.mp hx with ha|hv
    · exact (h.shorter X ha).trans (Nat.lt_succ_self _)
    rw [(Pool.mem_frozen.mp hv).2]
    exact Nat.lt_succ_self _
  · intro X hx
    obtain ⟨hv,he⟩ := Pool.mem_rest.mp hx
    have := h.length X hv
    omega
  · intro X hx he _
    exact Span.mem_atLength.mpr ⟨(h.valid X (hrest X hx)).span,he⟩
  · intro I hi hm
    have := h.visited I hm
    have he := (Span.mem_atLength.mp hi).2
    omega
  intro X hx I hi
  have he := (Span.mem_atLength.mp hi).2
  have hh := h.upper X (hrest X hx)
  exact ⟨.inl (by omega),fun H => by rw [H] at hh; omega⟩

theorem exists_scale (b : Grid) (r : ℕ) (hr : 1 ≤ r) (hl : r ≤ b.n) :
    ∃ a V M, Frame b r a V M (Span.atLength b r) := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases he : r = 0
    · subst r
      exact ⟨_,_,_,initial b⟩
    obtain ⟨a,V,M,h⟩ := ih (by omega) (by omega)
    obtain ⟨V',M',h'⟩ := h.finish hl
    exact ⟨_,_,_,h'.close⟩

end Frame

theorem History.exists_final (b : Grid) :
    ∃ (a V : Pool b) (M : Finset Span), History b b.n a V M ∧ a.Auxiliary ∧
      (∀ X ∈ V, X.Valid) ∧ (∀ X ∈ V, b.n ≤ X.span.len) := by
  obtain ⟨a,V,M,h⟩ := Frame.exists_scale b b.n b.npos le_rfl
  exact ⟨a,V,M,h.history,h.auxiliary,h.valid,h.length⟩

end Mbl.Heisenberg.Rotation
