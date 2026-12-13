module

public import Mbl.Heisenberg.Rotation.Corrections

/-!
# Positions of ordered pivots

For each row choose a changed spin furthest in the direction of the
list. The field variable supplied by the preliminary rotation may be
near this spin instead of at it. The margin in the ordering of the
list ensures both distinctness and the absence of all later pivots
from the bare energy comparison.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation

open Finset Mbl.Intervals

def coord (dir : Bool) (i : ℤ) := if dir then i else -i
def start (dir : Bool) (J : Span) := if dir then J.lo else -J.hi
def finish (dir : Bool) (J : Span) := if dir then J.hi else -J.lo

lemma start_finish {J : Span} {i : ℤ} (h : i ∈ J.cells) (dir : Bool) :
    start dir J ≤ coord dir i ∧ coord dir i ≤ finish dir J := by
  obtain ⟨hl,hr⟩ := Span.mem_cells.mp h
  cases dir <;> simp [start,finish,coord,hl,hr]

lemma start_len {b : Grid} {J : Span} (hv : J.Valid b) (dir : Bool) :
    start dir J + J.len = finish dir J + 1 := by
  unfold Span.Valid at hv
  cases dir <;> simp [start,finish,Span.len] <;> omega

lemma coord_near {b : Grid} {i z : ℤ} {r : ℕ} (h : z ∈ b.around i r) (dir : Bool) :
    coord dir i - r ≤ coord dir (b.cell z) ∧ coord dir (b.cell z) ≤ coord dir i + r := by
  obtain ⟨_,hl,hr⟩ := b.mem_around.mp h
  cases dir <;> simp [coord] <;> omega

variable {b : Grid} {u : List (Key b)} {d : Data b} {W T K Q : ℝ}

/-- The change nearest the leading edge determines the position of a row. -/
structure Positions (u : List (Key b)) where
  dir : Bool
  spin : Fin u.length → ↥b.volume
  valid : ∀ i, (u.get i).Valid
  hit : ∀ i, (u.get i).s (spin i) ≠ (u.get i).t (spin i)
  last : ∀ i, ∀ z ∈ (u.get i).change, coord dir z ≤ coord dir (b.cell (spin i))
  ahead : ∀ i j : Fin u.length, i < j →
    finish dir (u.get i).span + 10*R + 10 < coord dir (b.cell (spin j))

namespace Positions

lemma exists_of_ordered (hv : ∀ g ∈ u, g.Valid) (ho : Key.Ordered u) :
    Nonempty (Positions u) := by
  obtain ⟨dir,hdir⟩ : ∃ dir : Bool, ∀ i j : Fin u.length, i < j →
      ∃ z ∈ (u.get j).change, finish dir (u.get i).span + 10*R + 10 < coord dir z := by
    rcases ho with hr|hl
    · exact ⟨true,List.pairwise_iff_get.mp hr⟩
    · refine ⟨false,?_⟩
      intro i j hij
      obtain ⟨z,hz,h⟩ := List.pairwise_iff_get.mp hl i j hij
      refine ⟨z,hz,?_⟩
      simp only [finish,coord,Bool.false_eq_true,ite_false]
      omega
  have valid (i : Fin u.length) := hv _ (List.get_mem u i)
  have hh (i : Fin u.length) : ∃ p : ↥b.volume, (u.get i).s p ≠ (u.get i).t p ∧
      ∀ z ∈ (u.get i).change, coord dir z ≤ coord dir (b.cell p) := by
    obtain ⟨z,hz,hmax⟩ := (u.get i).change.exists_max_image (coord dir) (valid i).changed
    obtain ⟨p,hp,he⟩ := Key.mem_change.mp hz
    exact ⟨p,hp,he.symm ▸ hmax⟩
  choose spin hit last using hh
  refine ⟨⟨dir,spin,valid,hit,last,?_⟩⟩
  intro i j hij
  obtain ⟨z,hz,hle⟩ := hdir i j hij
  exact hle.trans_le (last j z hz)

variable (p : Positions u)

def pos (i : Fin u.length) := coord p.dir (b.cell (p.spin i))

lemma mem (i : Fin u.length) : b.cell (p.spin i) ∈ (u.get i).change :=
  Key.mem_change.mpr ⟨_,p.hit i,rfl⟩

lemma within (i : Fin u.length) :
    start p.dir (u.get i).span ≤ p.pos i ∧ p.pos i ≤ finish p.dir (u.get i).span :=
  start_finish ((p.valid i).change_subset (p.mem i)) _

lemma separated {i j : Fin u.length} (h : i < j) :
    p.pos i + 10*R + 10 < p.pos j := by
  have h₁ : finish p.dir (u.get i).span + 10*R + 10 < p.pos j := p.ahead i j h
  have h₂ := (p.within i).2
  omega

lemma strict : StrictMono p.pos := by
  intro i j h
  have := p.separated h
  omega

/-- Each chosen pivot is within R cells of the leading change. -/
def Near (π : Fin u.length → ℤ) (s : Finset (Fin u.length)) : Prop :=
  ∀ i ∈ s, π i ∈ b.around (b.cell (p.spin i)) R

variable {p} {π : Fin u.length → ℤ} {s : Finset (Fin u.length)}

lemma Near.bounds (hn : p.Near π s) {i : Fin u.length} (hi : i ∈ s) :
    p.pos i - R ≤ coord p.dir (b.cell (π i)) ∧ coord p.dir (b.cell (π i)) ≤ p.pos i + R :=
  coord_near (hn i hi) _

lemma Near.injective (hn : p.Near π s) : Set.InjOn π s := by
  have step (i j : Fin u.length) (hi : i ∈ s) (hj : j ∈ s) (h : i < j) :
      coord p.dir (b.cell (π i)) < coord p.dir (b.cell (π j)) := by
    have h₁ := hn.bounds hi
    have h₂ := hn.bounds hj
    have h₃ := p.separated h
    omega
  intro i hi j hj he
  rcases lt_trichotomy i j with h|h|h
  · exact ((step i j hi hj h).ne (by rw [he])).elim
  · exact h
  · exact ((step j i hj hi h).ne (by rw [he])).elim

lemma Near.earlier (hn : p.Near π s) {i j : Fin u.length} (hj : j ∈ s)
    (hh : π j ∈ (b.span ((u.get i).span.lo-2*R) ((u.get i).span.hi+2*R)).erase (π i)) :
    j < i := by
  obtain ⟨hne,hm⟩ := mem_erase.mp hh
  obtain ⟨_,hl,hr⟩ := b.mem_span.mp hm
  have hle : coord p.dir (b.cell (π j)) ≤ finish p.dir (u.get i).span + 2*R := by
    cases p.dir <;> simp only [coord,finish,Bool.false_eq_true,ite_false,ite_true] <;> omega
  by_contra! h
  rcases h.eq_or_lt with he|hlt
  · exact hne (by rw [he])
  have hf : finish p.dir (u.get i).span + 10*R + 10 < p.pos j := p.ahead i j hlt
  have := hn.bounds hj
  omega

lemma Near.subset (hn : p.Near π s) {J : Span} (hw : ∀ g ∈ u, g.span.Within J)
    {i : Fin u.length} (hi : i ∈ s) : π i ∈ J.sites b := by
  obtain ⟨I,hI,_,hbase,_,hsub⟩ := (p.valid i).shape
  obtain ⟨hv,hl,hr⟩ := b.mem_around.mp (hn i hi)
  have hx := b.mem_cells.mp (b.cell_mem hv)
  have h₁ := Span.mem_cells.mp (hsub (p.mem i))
  have h₂ := hbase.trans (hw _ (List.get_mem u i))
  simp only [Span.Within,Span.base,Span.expand] at h₂
  exact Span.mem_sites.mpr ⟨hv,by omega⟩

end Positions

end Mbl.Heisenberg.Rotation
