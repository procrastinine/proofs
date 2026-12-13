import Gacs.FlipDynamics

/-!
# Reading and flipping specified sets of spins

A clock reads its neighbourhood in the computational basis and writes
a function of that neighbourhood to the central spin. A Hamiltonian
term is a product of Pauli X operators. For a set of such terms, the
relative mask of the two density-matrix indices is the parity of the
number of chosen terms through each site.
-/

open Finset

noncomputable section

namespace Gacs.Readout

abbrev Config (S : Type*) := S → Bool

structure Spins (S I : Type*) where
  inputs : S → Finset S
  center : ∀ x, x ∈ inputs x
  rule : Config S → Config S
  local_rule : ∀ c d x, (∀ y ∈ inputs x, c y = d y) → rule c x = rule d x
  arms : I → Finset S
  site : I → S
  private_site : ∀ i j, site i ∈ arms j ↔ i = j

namespace Spins

variable {S I : Type*} [Fintype S] [DecidableEq S] [DecidableEq I]
  (s : Spins S I)

def flip (i : I) (a : Config S) (x : S) : Bool := if x ∈ s.arms i then !a x else a x

omit [Fintype S] [DecidableEq I] in
theorem undo (i : I) : Function.Involutive (s.flip i) := by
  intro a
  funext x
  by_cases h : x ∈ s.arms i <;> simp [flip,h]

def write (x : S) (a : Config S) := Function.update a x (s.rule a x)

def mask (A : Finset I) (x : S) : Bool :=
  decide ((A.filter fun i => x ∈ s.arms i).card % 2 = 1)

omit [Fintype S] [DecidableEq I] in
@[simp] theorem mask_empty (x : S) : s.mask ∅ x = false := by simp [mask]

omit [Fintype S] [DecidableEq I] in
@[simp] theorem mask_singleton (i : I) (x : S) : s.mask {i} x = decide (x ∈ s.arms i) := by
  by_cases hx : x ∈ s.arms i <;> simp [mask,filter_singleton,hx]

omit [Fintype S] in
theorem mask_private (A : Finset I) (i : I) :
    s.mask A (s.site i) = decide (i ∈ A) := by
  have hf : A.filter (fun j => s.site i ∈ s.arms j) = if i ∈ A then {i} else ∅ := by
    ext j
    by_cases h : i = j
    · subst j
      by_cases hi : i ∈ A <;> simp [hi,s.private_site]
    · by_cases hi : i ∈ A <;> simp [hi,s.private_site,h,Ne.symm h]
  unfold mask
  rw [hf]
  split <;> simp_all

omit [Fintype S] in
theorem mask_new (i : I) (A : Finset I) (x : S) (hi : i ∉ A) :
    s.mask (insert i A) x = if x ∈ s.arms i then !s.mask A x else s.mask A x := by
  unfold mask
  rw [filter_insert]
  split
  · rw [card_insert_of_notMem (fun h => hi (mem_filter.mp h).1)]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    omega
  · rfl

omit [Fintype S] in
theorem mask_toggle (i : I) (A : Finset I) (x : S) :
    s.mask (toggle i A) x = if x ∈ s.arms i then !s.mask A x else s.mask A x := by
  unfold toggle
  split
  · rename_i hi
    have he := s.mask_new i (A.erase i) x (notMem_erase _ _)
    rw [insert_erase hi] at he
    rw [he]
    split <;> simp
  · exact s.mask_new i A x ‹_›

def seen (A : Finset I) (x : S) := ∃ y ∈ s.inputs x, s.mask A y = true

def model : Model (Config S) I S where
  flip := s.flip
  undo := s.undo
  write := s.write
  keep A := by classical exact univ.filter fun x => ¬s.seen A x
  all := by classical simp [seen]

omit [DecidableEq I] in
theorem kept (A : Finset I) (x : S) :
    x ∈ s.model.keep A ↔ ∀ y ∈ s.inputs x, s.mask A y = false := by
  classical
  simp [model,seen]

omit [DecidableEq I] in
theorem lost (A : Finset I) :
    s.model.loss A = ((univ \ s.model.keep A).card : ℝ) := by
  unfold Model.loss
  rw [card_sdiff_of_subset (subset_univ _), card_univ,
    Nat.cast_sub (card_le_univ _)]

theorem loss_ge (A : Finset I) : (A.card:ℝ) ≤ s.model.loss A := by
  rw [s.lost]
  have h : A.image s.site ⊆ univ \ s.model.keep A := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    refine mem_sdiff.mpr ⟨mem_univ _, fun k => ?_⟩
    have he := (s.kept A (s.site i)).mp k _ (s.center _)
    simp [s.mask_private,hi] at he
  have hi : Function.Injective s.site := by
    intro i j he
    exact (s.private_site i j).mp (he.symm ▸ (s.private_site j j).mpr rfl)
  exact_mod_cast (card_image_of_injective A hi).symm.trans_le (card_le_card h)

theorem reads {r : ℝ} (hp : 0 < r) (h : ∀ i, s.model.loss {i} = r) : s.model.Reads r :=
  ⟨hp,s.loss_ge,h⟩

omit [DecidableEq I] in
theorem quiet {a : Config S} (ha : s.rule a = a) (i : I) (j : S) (hj : j ∈ s.model.keep {i}) :
    s.model.write j (s.model.flip i a) = s.model.flip i a := by
  have he : ∀ y ∈ s.inputs j, s.flip i a y = a y := by
    intro y hy
    have hh := (s.kept _ _).mp hj y hy
    simp only [mask_singleton, decide_eq_false_iff_not] at hh
    simp [flip, hh]
  change Function.update (s.flip i a) j (s.rule (s.flip i a) j) = s.flip i a
  rw [s.local_rule _ _ _ he, ha, ← he j (s.center j), Function.update_eq_self]

omit [DecidableEq I] in
theorem steady {a : Config S} (ha : s.rule a = a) (j : S) :
    s.model.write j a = a := by
  change Function.update a j (s.rule a j) = a
  rw [ha,Function.update_eq_self]

end Spins
end Gacs.Readout
