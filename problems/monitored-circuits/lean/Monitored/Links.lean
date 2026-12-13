module

public import Monitored.Columns

/-!
# Edges between consecutive gates on unmeasured wires
-/

@[expose] public section
noncomputable section

open Finset Real

namespace Monitored.Row

namespace Cylinder

def step : Option Node → Line → Finset (Node × Node)
  | some v, some w :: _ => {(v,w)}
  | _, _ => ∅

def links : Line → Finset (Node × Node)
  | [] => ∅
  | v::l => step v l ∪ links l

variable {l : Line} {u : Option Node} {v w x : Node} {f : Node → Bool}

@[simp] theorem mem_links_cons :
    (v,w) ∈ links (u::l) ↔
      (u = some v ∧ ∃ t, l = some w :: t) ∨ (v,w) ∈ links l := by
  rw [links, mem_union]
  cases u <;> cases l with
  | nil => simp [step]
  | cons a l => cases a <;> simp [step,eq_comm]

theorem link_incident (h : (v,w) ∈ links l) : some v ∈ l ∧ some w ∈ l.tail := by
  induction l with
  | nil => simp [links] at h
  | cons u l ih =>
    rcases mem_links_cons.mp h with ⟨rfl,t,rfl⟩|ht
    · simp
    · exact ⟨List.mem_cons_of_mem _ (ih ht).1,List.mem_of_mem_tail (ih ht).2⟩

def noRepeat : Line → Prop
  | [] => True
  | z::r => (∀ x, z = some x → some x ∉ r) ∧ noRepeat r

theorem unique_next (hl : noRepeat l) (hw : (v,w) ∈ links l) (hx : (v,x) ∈ links l) :
    w = x := by
  induction l with
  | nil => simp [links] at hw
  | cons u l ih =>
    rw [noRepeat] at hl
    rcases mem_links_cons.mp hw with ⟨hu,t,rfl⟩|ht <;>
      rcases mem_links_cons.mp hx with ⟨hu',s,hs⟩|ht'
    · exact Option.some.inj (List.cons.inj hs).1
    · exact (hl.1 v hu (link_incident ht').1).elim
    · exact (hl.1 v hu' (link_incident ht).1).elim
    · exact ih hl.2 ht ht'

theorem unique_prev (hl : noRepeat l) (hw : (w,v) ∈ links l) (hx : (x,v) ∈ links l) :
    w = x := by
  induction l with
  | nil => simp [links] at hw
  | cons u l ih =>
    rw [noRepeat] at hl
    rcases mem_links_cons.mp hw with ⟨hu,t,ht⟩|ht <;>
      rcases mem_links_cons.mp hx with ⟨hu',s,hs⟩|ht'
    · exact Option.some.inj (hu.symm.trans hu')
    · subst l
      exact (hl.2.1 v rfl (link_incident ht').2).elim
    · subst l
      exact (hl.2.1 v rfl (link_incident ht).2).elim
    · exact ih hl.2 ht ht'

theorem noRepeat_wire (p : Program) (i : ℕ) : noRepeat (wire i p) := by
  refine ⟨fun v hv h => (in_column h).1 (Option.some.inj hv).symm,?_⟩
  induction p with
  | nil => simp [column,noRepeat]
  | cons w p ih =>
    cases w with
    | join x y =>
      rw [column]
      split
      · refine ⟨fun v hv h => ?_,ih⟩
        have := (in_column h).2.1
        rw [← Option.some.inj hv] at this
        simp [Node.time] at this
      · exact ih
    | keep s =>
      rw [column]
      split
      · exact ih
      · exact ⟨by simp,ih⟩

def respects (f : Node → Bool) (l : Line) :=
  ∀ v w, (v,w) ∈ links l → f v = f w

theorem respects_iff (f : Node → Bool) (l : Line) :
    respects f l ↔ ∃ a, sat f a l := by
  induction l with
  | nil => simp [respects, links, sat]
  | cons u l ih =>
    have hs : respects f (u::l) ↔
        (∀ v w, u = some v → (∃ t, l = some w::t) → f v = f w) ∧ respects f l := by
      simp only [respects,mem_links_cons]
      exact ⟨fun h => ⟨fun v w hv hw => h v w (.inl ⟨hv,hw⟩),fun v w h' => h v w (.inr h')⟩,
        fun ⟨h,h'⟩ v w hv => hv.elim (fun he => h v w he.1 he.2) (h' v w)⟩
    rw [hs,ih]
    cases u with
    | none => simp [sat]
    | some v =>
      cases l with
      | nil => simp [sat]
      | cons w t =>
        cases w with
        | none => simp [sat]
        | some w => simp [sat]; grind

theorem separates_links {n : ℕ} {p : Program} (hp : Valid n p) :
    separates n (fun _ => false) p ↔
      ∃ g, g .input = false ∧ g .output = true ∧ ∀ i < n, respects g (wire i p) := by
  rw [separates_cols hp]
  constructor
  · rintro ⟨g,hi,ho,h⟩
    exact ⟨g,hi,ho,fun i hi' => (respects_iff _ _).mpr ⟨false,hi,h i hi'⟩⟩
  · rintro ⟨g,hi,ho,h⟩
    refine ⟨g,hi,ho,fun i hi' => ?_⟩
    obtain ⟨b,hb⟩ := (respects_iff _ _).mp (h i hi')
    rw [wire,sat,hi] at hb
    exact hb.1.symm ▸ hb.2

end Cylinder

end Monitored.Row
