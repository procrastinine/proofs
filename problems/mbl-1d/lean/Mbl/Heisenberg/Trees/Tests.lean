module

public import Mbl.Heisenberg.Trees.Pool
public import Mbl.Heisenberg.Trees.Certificate

/-!
# Counting ordered tests

Within a fixed direction, a valid ordered list is determined by the set
of its entries. We can therefore take every ordered selection of entries
from a pruned tree without a permutation factor. The construction and
its size bound are independent of the values of energy differences.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation.Tree

open Finset

variable {b : Grid} {T : Tree b} {I : Span} {u v : List (Key b)} {w : ℕ}

def coordinate (d : Bool) (g : Key b) := if d then g.span.hi else -g.span.lo

def Increasing (d : Bool) (u : List (Key b)) :=
  u.Pairwise (fun a b => coordinate d a < coordinate d b)

open scoped Classical in
def direction (u : List (Key b)) : Bool := decide (u.Pairwise Key.Rightward)

lemma increasing (ho : Key.Ordered u) (hv : ∀ g ∈ u, g.Valid) : Increasing (direction u) u := by
  classical
  by_cases hr : u.Pairwise Key.Rightward
  · simp only [direction,decide_eq_true hr]
    apply hr.imp_of_mem
    intro a b _ hb h
    obtain ⟨y,hy,hy'⟩ := h
    have hc := Span.mem_cells.mp ((hv b hb).change_subset hy)
    simp only [coordinate,↓reduceIte]
    omega
  · simp only [direction,decide_eq_false hr]
    apply (ho.resolve_left hr).imp_of_mem
    intro a b _ hb h
    obtain ⟨y,hy,hy'⟩ := h
    have hc := Span.mem_cells.mp ((hv b hb).change_subset hy)
    simp only [coordinate,Bool.false_eq_true,↓reduceIte]
    omega

lemma Increasing.nodup {d : Bool} (h : Increasing d u) : u.Nodup :=
  List.nodup_iff_pairwise_ne.mpr (List.Pairwise.imp
    (fun he e => ne_of_lt he (congrArg (coordinate d) e)) h)

lemma Increasing.unique {d : Bool} (h : Increasing d u) (h' : Increasing d v)
    (he : u.toFinset = v.toFinset) : u = v := by
  have hp : u.Perm v := (List.perm_ext_iff_of_nodup h.nodup h'.nodup).mpr fun g => by
    simpa only [List.mem_toFinset] using
      (show g ∈ u.toFinset ↔ g ∈ v.toFinset by rw [he])
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ => (lt_asymm h₁ h₂).elim) h h' hp

def selections (I : Span) (v : List (Key b)) : Set (List (Key b)) :=
  {u | u ⊆ v ∧ Key.Ordered u ∧ (∀ g ∈ u, g.Valid) ∧ (∀ g ∈ u, g.span.Within I)}

def selectionCode (u : List (Key b)) := (direction u,u.toFinset)

lemma selections_into (I : Span) (v : List (Key b)) :
    Set.MapsTo selectionCode (selections I v) ↑((univ : Finset Bool) ×ˢ v.toFinset.powerset) := by
  rintro u ⟨hu,_⟩
  apply mem_product.mpr
  refine ⟨mem_univ _,mem_powerset.mpr ?_⟩
  exact fun _ h => List.mem_toFinset.mpr (hu (List.mem_toFinset.mp h))

lemma selections_inj (I : Span) (v : List (Key b)) :
    Set.InjOn selectionCode (selections I v) := by
  rintro u ⟨_,ho,hv,_⟩ u' ⟨_,ho',hv',_⟩ he
  have hu := increasing ho hv
  have hu' := increasing ho' hv'
  obtain ⟨hd,he⟩ := Prod.mk.inj he
  rw [hd] at hu
  exact hu.unique hu' he

lemma finite_selections (I : Span) (v : List (Key b)) : (selections I v).Finite :=
  Set.Finite.of_injOn (selections_into _ _) (selections_inj _ _) (finite_toSet _)

def ordered (I : Span) (v : List (Key b)) : Finset (List (Key b)) :=
  (finite_selections I v).toFinset

lemma mem_ordered : u ∈ ordered I v ↔
    u ⊆ v ∧ Key.Ordered u ∧ (∀ g ∈ u, g.Valid) ∧ (∀ g ∈ u, g.span.Within I) :=
  Set.Finite.mem_toFinset _

theorem card_ordered (I : Span) (v : List (Key b)) : (ordered I v).card ≤ 2*2^v.length := by
  refine (card_le_card_of_injOn selectionCode
    (t := (univ : Finset Bool) ×ˢ v.toFinset.powerset) ?_ ?_).trans ?_
  · simpa only [ordered,Set.Finite.coe_toFinset] using selections_into I v
  · simpa only [ordered,Set.Finite.coe_toFinset] using selections_inj I v
  · rw [card_product,card_univ,Fintype.card_bool,card_powerset]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) v.toFinset_card_le)

def tests (b : Grid) (I : Span) (w : ℕ) : Finset (List (Key b)) :=
  (pool b I w).biUnion fun T =>
    (outputs b I).biUnion fun s => ordered I (T.keys s)

theorem mem_tests_iff :
    u ∈ tests b I w ↔ ∃ T : Tree b, T.Coded ∧ T.span = I ∧ T.weight = w ∧
      ∃ s, u ⊆ T.keys s ∧ Key.Ordered u ∧ (∀ g ∈ u, g.Valid) ∧ (∀ g ∈ u, g.span.Within I) := by
  constructor
  · intro hu
    obtain ⟨T,ht,hs⟩ := mem_biUnion.mp hu
    obtain ⟨hv,hI,hw⟩ := mem_pool.mp ht
    obtain ⟨s,_,ho⟩ := mem_biUnion.mp hs
    exact ⟨T,hv,hI,hw,s,mem_ordered.mp ho⟩
  · rintro ⟨T,hv,rfl,rfl,s,ho⟩
    refine mem_biUnion.mpr ⟨T,mem_pool.mpr ⟨hv,rfl,rfl⟩,mem_biUnion.mpr
      ⟨_,mem_outputs _ s,?_⟩⟩
    rw [hv.keys_mask s]
    exact mem_ordered.mpr ho

theorem tests_valid (hu : u ∈ tests b I w) :
    I.len ≤ 121*w ∧ u.length ≤ w ∧ Key.Ordered u ∧
      (∀ g ∈ u, g.Valid) ∧ (∀ g ∈ u, g.span.Within I) := by
  obtain ⟨T,hv,rfl,rfl,s,hsub,ho,hg,hw⟩ := mem_tests_iff.mp hu
  have hl := (increasing ho hg).nodup.subperm hsub
  exact ⟨hv.width,hl.length_le.trans (hv.marks s),ho,hg,hw⟩

theorem tests_count (hI : I.Valid b) (hw : 1 ≤ w) :
    ((tests b I w).card:ℝ) ≤ Real.exp (81000*b.B*w) := by
  have h : (tests b I w).card ≤ 5^(16200*b.B*w) := by
    refine (card_biUnion_le_card_mul _ _ (5^(200*b.B*w)) ?_).trans ?_
    · intro T ht
      obtain ⟨hv,hs,hw'⟩ := mem_pool.mp ht
      refine (card_biUnion_le_card_mul _ _ (2*2^w) ?_).trans ?_
      · intro s _
        exact (card_ordered _ _).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ((hv.marks _).trans_eq hw')))
      · apply (Nat.mul_le_mul_right _ (card_outputs hI)).trans
        rw [← pow_succ',← pow_add]
        have hlen : I.len ≤ 121*w := by rw [← hs,← hw']; exact hv.width
        have hm := Nat.mul_le_mul_left b.B hlen
        have hc := Nat.le_mul_of_pos_left w b.Bpos
        rw [mul_left_comm,← mul_assoc] at hm
        rw [mul_assoc] at hm ⊢
        exact (Nat.pow_le_pow_right (by decide : 0 < 2) (show b.B*I.len+(w+1) ≤
          200*(b.B*w) by omega)).trans (Nat.pow_le_pow_left (by decide) _)
    · apply (Nat.mul_le_mul_right _ (card_pool b I w)).trans
      rw [← pow_add,← add_mul,← add_mul]
  have hh := exp_count h
  convert hh using 2
  push_cast
  ring

def family (b : Grid) (q : ℕ) (hq : 81000 ≤ q) : Family b q where
  tests := tests b
  count I hi _ hw := (tests_count hi hw).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hq) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))
  valid _ _ _ _ _ hu := by
    obtain ⟨hi,hl,ho⟩ := tests_valid hu
    exact ⟨hi.trans (Nat.mul_le_mul_right _ (by omega)),hl.trans (Nat.le_mul_of_pos_left _
      (by omega)),ho⟩

end Mbl.Heisenberg.Rotation.Tree
