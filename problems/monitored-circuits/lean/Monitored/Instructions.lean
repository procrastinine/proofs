module

public import Monitored.Sampling

/-!
# From a tape of gate draws to two-site operations and cuts
-/

@[expose] public section
noncomputable section

open Finset Real

namespace Monitored.Row

namespace Cylinder

inductive Op where
  | join (x y : ℕ)
  | keep (s : Finset ℕ)
  deriving DecidableEq

abbrev Program := List Op

def Op.valid (n : ℕ) : Op → Prop
  | join x y => x < n ∧ y < n ∧ x ≠ y
  | keep s => s ⊆ range n

def Valid (n : ℕ) (p : Program) := ∀ w ∈ p, Op.valid n w

def instructions (n : ℕ) (u : List ℕ) : Program :=
  u.map fun i => .join i ((i+1)%n)

def program (n : ℕ) : Tape → Program
  | [] => []
  | (u,s)::z => instructions n u ++ .keep s :: program n z

def separates (n : ℕ) : Labels → Program → Prop
  | a, [] => ∀ i < n, a i = true
  | a, .join x y :: p => a x = a y ∧ separates n a p
  | a, .keep s :: p => ∃ b, wireConstraint s a b ∧ separates n b p

variable {n k m : ℕ}

theorem valid_program (hn : 2 ≤ n) {z : Tape}
    (hz : ∀ r ∈ z, Allowed n k m r) : Valid n (program n z) := by
  induction z with
  | nil => simp [Valid, program]
  | cons r z ih =>
    obtain ⟨u,s⟩ := r
    obtain ⟨hh,ht⟩ := List.forall_mem_cons.mp hz
    intro w hw
    rcases List.mem_append.mp hw with hi | hr
    · obtain ⟨i,hiu,rfl⟩ := List.mem_map.mp hi
      have h : i < n := hh.1.2 i hiu
      refine ⟨h,Nat.mod_lt _ (by omega),?_⟩
      by_cases hl : i+1 < n
      · rw [Nat.mod_eq_of_lt hl]; omega
      · rw [show i+1 = n by omega, Nat.mod_self]; omega
    · rcases List.mem_cons.mp hr with rfl | h
      · exact hh.2.1
      · exact ih ht w h

theorem separates_layer (n : ℕ) (a : Labels) (u : List ℕ) (p : Program) :
    separates n a (instructions n u ++ p) ↔
      gateConstraint n u.toFinset a ∧ separates n a p := by
  induction u with
  | nil => simp [instructions, gateConstraint]
  | cons i u ih =>
    rw [show instructions n (i::u) = Op.join i ((i+1)%n) :: instructions n u from rfl,
      List.cons_append, separates, ih, List.toFinset_cons]
    simp only [gateConstraint, forall_mem_insert, and_assoc]

theorem separates_iff (n : ℕ) (a : Labels) (z : Tape) :
    separates n a (program n z) ↔ barrier n a (rows z) := by
  induction z generalizing a with
  | nil => rfl
  | cons r z ih =>
    obtain ⟨u,s⟩ := r
    simp only [program, separates_layer, separates, rows, barrier, ih]

end Cylinder

end Monitored.Row
