import Kpz.Profile.ScatterGaugeTable

/-!
# Two orders of a common spatial chain

A chain consists of cells, each containing the same finite set of
slots, and a signed list of extra entries. The two orderings have
opposite signs on the right, with identical spatial cells in between.
The cuts immediately before and after each cell allow us to recover
the sum of all its spins by subtraction.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Real
open scoped ProbabilityTheory NNReal ComplexConjugate
namespace Kpz.Profile.Gauge.Chain
open Scatter Cut

variable {d n j : ℕ} [NeZero d] {α β : Type} [Fintype α] [Fintype β]
  [DecidableEq α] [DecidableEq β] {R K ε N s : ℝ}

abbrev Index (α β : Type) (j : ℕ) := (Fin j × β) ⊕ α
abbrev Boundary (j : ℕ) := Bool × Bool × Fin j

def block (α β : Type) [Fintype β] (i : Fin j) : List (Index α β j) :=
  (Finset.univ : Finset β).toList.map (fun x => Sum.inl (i,x))

def region (α β : Type) [Fintype β] (v : List (Fin j)) :=
  v.flatMap (block α β)

def flank (β : Type) (j : ℕ) (b : α → Bool) (t : Bool) : List (Index α β j) :=
  ((Finset.univ : Finset α).filter (fun a => b a = t)).toList.map Sum.inr

def word (β : Type) [Fintype β] (j : ℕ) (b : α → Bool) (t : Bool) :=
  flank β j b (!t) ++ region α β (List.finRange j) ++ flank β j b t

def tail (β : Type) [Fintype β] (j : ℕ) (b : α → Bool) (t : Bool) (k : ℕ) :=
  region α β ((List.finRange j).drop k) ++ flank β j b t

def start (β : Type) [Fintype β] (j : ℕ) (b : α → Bool) (t : Bool) (k : ℕ) :=
  flank β j b (!t) ++ region α β ((List.finRange j).take k)

variable (b : α → Bool) (t : Bool)

@[simp] lemma mem_flank (a : α) :
    Sum.inr a ∈ flank β j b t ↔ b a = t := by simp [flank]

@[simp] lemma not_mem_flank (x : Fin j × β) :
    Sum.inl x ∉ flank β j b t := by simp [flank]

@[simp] lemma mem_region (v : List (Fin j)) (x : Fin j × β) :
    Sum.inl x ∈ region α β v ↔ x.1 ∈ v := by
  rcases x with ⟨i,y⟩
  simp [region,block]

@[simp] lemma not_mem_region (v : List (Fin j)) (a : α) :
    Sum.inr a ∉ region α β v := by simp [region,block]

lemma flank_nodup : (flank β j b t).Nodup :=
  List.Nodup.map Sum.inr_injective (Finset.nodup_toList _)

lemma region_nodup {v : List (Fin j)} (hv : v.Nodup) : (region α β v).Nodup := by
  rw [region,List.nodup_flatMap]
  refine ⟨fun i _ => List.Nodup.map ?_ (Finset.nodup_toList _),?_⟩
  · intro x y he
    simpa using he
  exact List.Pairwise.imp (fun {i k} h => List.disjoint_left.mpr (by
    rintro (⟨l,u⟩|x) <;> simp [block]; grind)) hv

theorem word_nodup : (word β j b t).Nodup := by
  refine List.Nodup.append ?_ (flank_nodup b t) ?_
  · refine List.Nodup.append (flank_nodup b _) (region_nodup (List.nodup_finRange j)) ?_
    exact List.disjoint_left.mpr (by rintro (x|a) <;> simp)
  exact List.disjoint_left.mpr (by rintro (x|a) <;> simp; grind)

theorem word_perm : (word β j b false).Perm (word β j b true) := by
  unfold word
  simp only [Bool.not_false,Bool.not_true,List.append_assoc]
  refine List.perm_append_comm.trans ?_
  rw [List.append_assoc]
  exact List.perm_append_comm_assoc _ _ _

theorem split (k : ℕ) : start β j b t k ++ tail β j b t k = word β j b t := by
  unfold start tail word region
  rw [List.append_assoc,←List.append_assoc _ _ (flank β j b t),←List.flatMap_append,
    List.take_append_drop,List.append_assoc]

theorem next (i : Fin j) : tail β j b t i = block α β i ++ tail β j b t (i.val+1) := by
  unfold tail region
  rw [List.drop_eq_getElem_cons (show i.val < (List.finRange j).length by simp),
    List.flatMap_cons,List.append_assoc]
  simp

theorem tail_nodup (k : ℕ) : (tail β j b t k).Nodup := by
  have hw := word_nodup (β:=β) (j:=j) b t
  rw [←split b t k] at hw
  exact hw.of_append_right

def position (v : Bool × Fin j) := v.2.val + if v.1 then 1 else 0

def cuts (β : Type) [Fintype β] (j : ℕ) (b : α → Bool) :
    Cuts (Boundary j) (word β j b false) (word β j b true) where
  final x := x.1
  left x := start β j b x.1 (position x.2)
  right x := tail β j b x.1 (position x.2)
  split x := by
    classical
    rw [split]
    cases x.1 <;> rfl

end Kpz.Profile.Gauge.Chain
