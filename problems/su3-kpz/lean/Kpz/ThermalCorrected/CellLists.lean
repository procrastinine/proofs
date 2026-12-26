import Kpz.ThermalCorrected.GroupedRenewal

/-!
# Reading a list of blocks cell by cell

The first long block of a list completes its first cell. Splitting there
turns a sum over compositions of an interval into a sum over the first
cell and a composition of what remains. Reading from the other end gives
the same statement for the last cell of an interval that ends at a
selected cut.
-/

noncomputable section

open Finset Filter
open scoped Topology

namespace Kpz.ThermalTransport.FiniteRow.Renewal

open Kpz.ThermalState.Block

variable {m n : ℕ} {E : Type*} [AddCommMonoid E]

namespace Cell

lemma blocks_cons (j : Fin m) (t : List (Fin m)) (k : ℕ) :
    blocks (j::t,k) = j.val :: blocks (t,k) := rfl

lemma first_unique {c c' : Cell m} {ks ks' : List ℕ}
    (h : blocks c ++ ks = blocks c' ++ ks') : c = c' ∧ ks = ks' := by
  obtain ⟨t,k⟩ := c
  obtain ⟨t',k'⟩ := c'
  induction t generalizing t' with
  | nil =>
    cases t' with
    | nil =>
      simp only [blocks,List.map_nil,List.nil_append,List.cons_append,List.cons.injEq] at h
      exact ⟨by rw [show k = k' by omega],h.2⟩
    | cons j t' =>
      simp only [blocks,List.map_nil,List.map_cons,List.nil_append,List.cons_append,
        List.cons.injEq] at h
      have := j.isLt
      omega
  | cons i t ih =>
    cases t' with
    | nil =>
      simp only [blocks,List.map_nil,List.map_cons,List.nil_append,List.cons_append,
        List.cons.injEq] at h
      have := i.isLt
      omega
    | cons j t' =>
      rw [blocks_cons,blocks_cons,List.cons_append,List.cons_append,List.cons.injEq] at h
      obtain ⟨he,hk⟩ := ih t' h.2
      rw [Prod.mk.injEq] at he
      exact ⟨by rw [Fin.ext h.1,he.1,he.2],hk⟩

lemma blocks_injective : Function.Injective (blocks (m:=m)) := fun c c' h =>
  (first_unique (ks:=[]) (ks':=[]) (by rw [h])).1

lemma blocks_mem (c : Cell m) : blocks c ∈ pieces (size c) := (mem_pieces _ _).mpr rfl

/-- The cells of at most n sites. -/
def upTo (m n : ℕ) : Finset (Cell m) :=
  ((range (n+1)).biUnion pieces).preimage blocks blocks_injective.injOn

@[simp] lemma mem_upTo {c : Cell m} : c ∈ upTo m n ↔ size c ≤ n := by
  rw [upTo,mem_preimage,mem_biUnion]
  constructor
  · rintro ⟨k,hk,hc⟩
    rw [mem_pieces] at hc
    have := mem_range.mp hk
    change span (blocks c) 0 ≤ n
    omega
  · exact fun h => ⟨size c,mem_range.mpr (by omega),blocks_mem c⟩

/-- Compositions without a long block. -/
def shorts (m n : ℕ) : Finset (List ℕ) := (pieces n).filter fun js => ∀ j ∈ js, j < m

lemma span_blocks_append (c : Cell m) (ks : List ℕ) :
    span (blocks c ++ ks) 0 = size c + span ks 0 := by
  rw [span_append,span_eq]
  rfl

lemma append_mem {c : Cell m} {ks : List ℕ} (hc : size c ≤ n)
    (hk : ks ∈ pieces (n-size c)) : blocks c ++ ks ∈ pieces n := by
  rw [mem_pieces] at hk ⊢
  rw [span_blocks_append,hk]
  omega

lemma last_mem (c : Cell m) : c.2+m ∈ blocks c := by simp [blocks]

lemma first_exists (js : List ℕ) (h : ¬ ∀ j ∈ js, j < m) :
    ∃ (c : Cell m) (ks : List ℕ), js = blocks c ++ ks := by
  induction js with
  | nil => simp at h
  | cons j js ih =>
    by_cases hj : j < m
    · obtain ⟨c,ks,hc⟩ := ih (fun hh => h (by simpa [hj] using hh))
      exact ⟨(⟨j,hj⟩::c.1,c.2),ks,by rw [blocks_cons,List.cons_append,hc]⟩
    · refine ⟨([],j-m),js,?_⟩
      simp only [blocks,List.map_nil,List.nil_append,List.cons_append,List.cons.injEq,and_true]
      omega

/-- Exposing the first cell of an interval. -/
theorem first_sum (m n : ℕ) (f : List ℕ → E) :
    ∑ js ∈ pieces n, f js =
      ∑ c ∈ upTo m n, ∑ ks ∈ pieces (n-size c), f (blocks c ++ ks) +
        ∑ js ∈ shorts m n, f js := by
  rw [← sum_filter_not_add_sum_filter (pieces n) (fun js => ∀ j ∈ js, j < m),shorts]
  congr 1
  rw [Finset.sum_sigma']
  symm
  refine sum_nbij (fun x => blocks x.1 ++ x.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    obtain ⟨h₁,h₂⟩ := mem_sigma.mp hx
    refine mem_filter.mpr ⟨append_mem (mem_upTo.mp h₁) h₂,fun h => ?_⟩
    have := h _ (List.mem_append_left _ (last_mem x.1))
    omega
  · rintro ⟨c,ks⟩ _ ⟨c',ks'⟩ _ h
    obtain ⟨rfl,rfl⟩ := first_unique h
    rfl
  · intro js hj
    obtain ⟨h₁,h₂⟩ := mem_filter.mp (mem_coe.mp hj)
    obtain ⟨c,ks,rfl⟩ := first_exists js h₂
    rw [mem_pieces,span_blocks_append] at h₁
    exact ⟨⟨c,ks⟩,mem_coe.mpr (mem_sigma.mpr ⟨mem_upTo.mpr (by dsimp only; omega),
      (mem_pieces _ _).mpr (by dsimp only; omega)⟩),rfl⟩

lemma marked_nil (m : ℕ) : marked m [] := trivial

lemma marked_concat {ks : List ℕ} {j : ℕ} : marked m (ks ++ [j]) ↔ m ≤ j := by
  simp [marked]

lemma marked_append (ks : List ℕ) (c : Cell m) : marked m (ks ++ blocks c) := by
  rw [blocks,← List.append_assoc,marked_concat]
  omega

lemma tail_unique {ks ks' : List ℕ} {t t' : List (Fin m)} (hk : marked m ks)
    (hk' : marked m ks') (h : ks ++ t.map Fin.val = ks' ++ t'.map Fin.val) :
    ks = ks' ∧ t = t' := by
  induction t using List.reverseRecOn generalizing t' with
  | nil =>
    induction t' using List.reverseRecOn with
    | nil => simpa using h
    | append_singleton t' j _ =>
      rw [List.map_nil,List.append_nil,List.map_append,← List.append_assoc] at h
      rw [h,List.map_singleton,marked_concat] at hk
      exact absurd j.isLt (by omega)
  | append_singleton t i ih =>
    induction t' using List.reverseRecOn with
    | nil =>
      rw [List.map_nil,List.append_nil,List.map_append,← List.append_assoc] at h
      rw [← h,List.map_singleton,marked_concat] at hk'
      exact absurd i.isLt (by omega)
    | append_singleton t' j _ =>
      rw [List.map_append,List.map_append,← List.append_assoc,← List.append_assoc,
        List.map_singleton,List.map_singleton] at h
      obtain ⟨h₁,h₂⟩ := List.append_inj' h rfl
      obtain ⟨rfl,rfl⟩ := ih h₁
      exact ⟨rfl,by rw [Fin.ext (List.cons.inj h₂).1]⟩

lemma last_unique {c c' : Cell m} {ks ks' : List ℕ} (hk : marked m ks) (hk' : marked m ks')
    (h : ks ++ blocks c = ks' ++ blocks c') : c = c' ∧ ks = ks' := by
  rw [blocks,blocks,← List.append_assoc,← List.append_assoc] at h
  obtain ⟨h₁,h₂⟩ := List.append_inj' h rfl
  obtain ⟨rfl,ht⟩ := tail_unique hk hk' h₁
  have h₃ : c.2 = c'.2 := by have := (List.cons.inj h₂).1; omega
  exact ⟨Prod.ext ht h₃,rfl⟩

lemma tail_exists (m : ℕ) (js : List ℕ) :
    ∃ (ks : List ℕ) (t : List (Fin m)), marked m ks ∧ js = ks ++ t.map Fin.val := by
  induction js using List.reverseRecOn with
  | nil => exact ⟨[],[],marked_nil m,rfl⟩
  | append_singleton js j ih =>
    by_cases hj : j < m
    · obtain ⟨ks,t,hk,rfl⟩ := ih
      exact ⟨ks,t ++ [⟨j,hj⟩],hk,by simp⟩
    · exact ⟨js ++ [j],[],marked_concat.mpr (by omega),by simp⟩

lemma last_exists {js : List ℕ} (h : marked m js) (h₀ : js ≠ []) :
    ∃ (c : Cell m) (ks : List ℕ), marked m ks ∧ js = ks ++ blocks c := by
  induction js using List.reverseRecOn with
  | nil => exact absurd rfl h₀
  | append_singleton js j _ =>
    rw [marked_concat] at h
    obtain ⟨ks,t,hk,rfl⟩ := tail_exists m js
    exact ⟨(t,j-m),ks,hk,by rw [blocks,List.append_assoc,Nat.sub_add_cancel h]⟩

open scoped Classical in
/-- Compositions ending at a selected cut. -/
def cuts (m n : ℕ) : Finset (List ℕ) := (pieces n).filter (marked m)

lemma mem_cuts {js : List ℕ} : js ∈ cuts m n ↔ span js 0 = n ∧ marked m js := by
  classical
  rw [cuts,mem_filter,mem_pieces]

lemma cuts_zero (m : ℕ) : cuts m 0 = {[]} := by
  ext js
  rw [mem_cuts,← mem_pieces,pieces,mem_singleton]
  exact ⟨And.left,fun h => ⟨h,h ▸ marked_nil m⟩⟩

/-- Exposing the last cell of an interval that ends at a selected cut. -/
theorem last_sum (m : ℕ) (hn : 0 < n) (f : List ℕ → E) :
    ∑ js ∈ cuts m n, f js =
      ∑ c ∈ upTo m n, ∑ ks ∈ cuts m (n-size c), f (ks ++ blocks c) := by
  rw [Finset.sum_sigma']
  symm
  refine sum_nbij (fun x => x.2 ++ blocks x.1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    obtain ⟨h₁,h₂⟩ := mem_sigma.mp hx
    rw [mem_upTo] at h₁
    rw [mem_cuts] at h₂ ⊢
    refine ⟨?_,marked_append _ _⟩
    rw [span_append,span_eq,h₂.1]
    change n - size x.1 + size x.1 = n
    omega
  · rintro ⟨c,ks⟩ hx ⟨c',ks'⟩ hy h
    have h₁ := (mem_cuts.mp (mem_sigma.mp (mem_coe.mp hx)).2).2
    have h₂ := (mem_cuts.mp (mem_sigma.mp (mem_coe.mp hy)).2).2
    obtain ⟨rfl,rfl⟩ := last_unique h₁ h₂ h
    rfl
  · intro js hj
    obtain ⟨h₁,h₂⟩ := mem_cuts.mp (mem_coe.mp hj)
    obtain ⟨c,ks,hk,rfl⟩ := last_exists h₂ (by rintro rfl; simp [span] at h₁; omega)
    rw [span_append,span_eq] at h₁
    change span ks 0 + size c = n at h₁
    exact ⟨⟨c,ks⟩,mem_coe.mpr (mem_sigma.mpr ⟨mem_upTo.mpr (by dsimp only; omega),
      mem_cuts.mpr ⟨by dsimp only; omega,hk⟩⟩),rfl⟩

end Cell

end Kpz.ThermalTransport.FiniteRow.Renewal
