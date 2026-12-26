import Kpz.ThermalCorrected.CellLists
import Kpz.ThermalCorrected.ClusterMoment

/-!
# Strings of bounded total length

Only finitely many strings of cells fit into an interval. The same holds for
other items with positive lengths when finitely many of them have a given
length. A sum over such strings can be read from either end, by separating
the empty string and then the first or the last item.
-/

noncomputable section

open Finset

namespace Kpz.ThermalTransport.FiniteRow.Renewal

variable {N : ℕ} {E : Type*} [AddCommMonoid E] {I : Type}

/-- Items with positive lengths, and the finite set of items with length
at most N. -/
structure Lengths (len : I → ℕ) (items : ℕ → Finset I) : Prop where
  mem : ∀ {i : I} {N : ℕ}, i ∈ items N ↔ len i ≤ N
  pos : ∀ i, 1 ≤ len i

namespace Lengths

variable {len : I → ℕ} {items : ℕ → Finset I}

private def bounded (len : I → ℕ) (items : ℕ → Finset I) : ℕ → ℕ → Finset (List I)
  | 0, _ => {[]}
  | k+1, N => by
      classical
      exact insert [] ((items N).biUnion fun x =>
        (bounded len items k (N-len x)).image (List.cons x))

/-- Strings of total length at most N. -/
def strings (len : I → ℕ) (items : ℕ → Finset I) (N : ℕ) : Finset (List I) :=
  bounded len items N N

lemma total_cons (x : I) (l : List I) : duration len (x::l) = len x + duration len l := by
  simp [duration]

lemma total_append (l l' : List I) :
    duration len (l ++ l') = duration len l + duration len l' := by
  simp [duration]

variable (h : Lengths len items)
include h

private lemma mem_bounded {k N : ℕ} (hk : N ≤ k) {l : List I} :
    l ∈ bounded len items k N ↔ duration len l ≤ N := by
  classical
  induction l generalizing k N with
  | nil => cases k <;> simp [bounded,duration]
  | cons x l ih =>
    have hx := h.pos x
    rw [total_cons]
    cases k with
    | zero =>
      rw [bounded,mem_singleton]
      constructor
      · intro h
        exact absurd h (by simp)
      · intro h
        omega
    | succ k =>
      rw [bounded,mem_insert,mem_biUnion]
      constructor
      · rintro (h'|⟨y,hy,h'⟩)
        · exact absurd h' (by simp)
        · obtain ⟨l',hl,he⟩ := mem_image.mp h'
          obtain ⟨rfl,rfl⟩ := List.cons.inj he
          have h₂ := h.mem.mp hy
          have h₃ := (ih (by omega)).mp hl
          omega
      · intro h'
        refine .inr ⟨x,h.mem.mpr (by omega),mem_image.mpr ⟨l,?_,rfl⟩⟩
        rw [ih (by omega)]
        omega

@[simp] lemma mem_strings {l : List I} : l ∈ strings len items N ↔ duration len l ≤ N :=
  h.mem_bounded le_rfl

private lemma strings_split (f : List I → E) :
    ∑ l ∈ strings len items N, f l =
      f [] + ∑ l ∈ (strings len items N).filter (· ≠ []), f l := by
  classical
  have he : (strings len items N).filter (· = []) = {[]} := by
    ext l
    rw [mem_filter,h.mem_strings,mem_singleton]
    constructor
    · exact fun h => h.2
    · rintro rfl
      simp [duration]
  rw [← sum_filter_add_sum_filter_not _ (· = []),he,sum_singleton]

theorem sum_strings (f : List I → E) :
    ∑ l ∈ strings len items N, f l =
      f [] + ∑ x ∈ items N, ∑ l ∈ strings len items (N-len x), f (x::l) := by
  rw [h.strings_split,Finset.sum_sigma']
  congr 1
  symm
  refine sum_nbij (fun z => z.1::z.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro z hz
    obtain ⟨h₁,h₂⟩ := mem_sigma.mp hz
    rw [h.mem] at h₁
    rw [h.mem_strings] at h₂
    exact mem_filter.mpr ⟨h.mem_strings.mpr (by rw [total_cons]; omega),by simp⟩
  · rintro ⟨x,l⟩ _ ⟨x',l'⟩ _ h
    obtain ⟨rfl,rfl⟩ := List.cons.inj h
    rfl
  · intro l hl
    obtain ⟨h₁,h₀⟩ := mem_filter.mp (mem_coe.mp hl)
    obtain ⟨x,l,rfl⟩ := List.exists_cons_of_ne_nil h₀
    rw [h.mem_strings,total_cons] at h₁
    exact ⟨⟨x,l⟩,mem_coe.mpr (mem_sigma.mpr ⟨h.mem.mpr (by dsimp only; omega),
      h.mem_strings.mpr (by dsimp only; omega)⟩),rfl⟩

theorem sum_strings_last (f : List I → E) :
    ∑ l ∈ strings len items N, f l =
      f [] + ∑ x ∈ items N, ∑ l ∈ strings len items (N-len x), f (l ++ [x]) := by
  have ht (l : List I) (x : I) : duration len (l ++ [x]) = duration len l + len x := by
    simp [duration]
  rw [h.strings_split,Finset.sum_sigma']
  congr 1
  symm
  refine sum_nbij (fun z => z.2 ++ [z.1]) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro z hz
    obtain ⟨h₁,h₂⟩ := mem_sigma.mp hz
    rw [h.mem] at h₁
    rw [h.mem_strings] at h₂
    exact mem_filter.mpr ⟨h.mem_strings.mpr (by rw [ht]; omega),by simp⟩
  · rintro ⟨x,l⟩ _ ⟨x',l'⟩ _ h
    obtain ⟨rfl,h'⟩ := List.append_inj' h rfl
    obtain rfl := (List.cons.inj h').1
    rfl
  · intro l hl
    obtain ⟨h₁,h₀⟩ := mem_filter.mp (mem_coe.mp hl)
    obtain ⟨l,x,rfl⟩ := List.eq_nil_or_concat' l |>.resolve_left h₀
    rw [h.mem_strings,ht] at h₁
    exact ⟨⟨x,l⟩,mem_coe.mpr (mem_sigma.mpr ⟨h.mem.mpr (by dsimp only; omega),
      h.mem_strings.mpr (by dsimp only; omega)⟩),rfl⟩

end Lengths

namespace Cell

variable {m : ℕ}

lemma lengths (m : ℕ) : Lengths (size (m:=m)) (upTo m) :=
  ⟨mem_upTo,fun x => (Nat.le_add_left 1 m).trans (lower x)⟩

/-- The number of sites of a string of cells. -/
abbrev total (l : List (Cell m)) : ℕ := duration size l

lemma total_cons (x : Cell m) (l : List (Cell m)) : total (x::l) = size x + total l :=
  Lengths.total_cons x l

lemma total_append (l l' : List (Cell m)) : total (l ++ l') = total l + total l' :=
  Lengths.total_append l l'

lemma total_concat (l : List (Cell m)) (x : Cell m) : total (l ++ [x]) = total l + size x := by
  simp [duration]

/-- Strings with at most N sites. -/
abbrev strings (m N : ℕ) : Finset (List (Cell m)) := Lengths.strings size (upTo m) N

lemma mem_strings {l : List (Cell m)} : l ∈ strings m N ↔ total l ≤ N :=
  (lengths m).mem_strings

theorem sum_strings (f : List (Cell m) → E) :
    ∑ l ∈ strings m N, f l =
      f [] + ∑ x ∈ upTo m N, ∑ l ∈ strings m (N-size x), f (x::l) :=
  (lengths m).sum_strings f

theorem sum_strings_last (f : List (Cell m) → E) :
    ∑ l ∈ strings m N, f l =
      f [] + ∑ x ∈ upTo m N, ∑ l ∈ strings m (N-size x), f (l ++ [x]) :=
  (lengths m).sum_strings_last f

end Cell

end Kpz.ThermalTransport.FiniteRow.Renewal
