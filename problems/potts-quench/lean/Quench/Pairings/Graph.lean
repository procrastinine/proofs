module

public import Quench.Pairings.Join
public import Quench.Matrices.PositiveBranch

/-!
# Matchings with a marked cut and their reachable states
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Bethe.Pairings

open Four
open scoped Classical

variable {n m : ℕ}

abbrev State (n : ℕ) := Matching n × Fin (2*n)

/-- The cut marked by `k` precedes site `k`. Only a join at that cut moves the mark. -/
def nextCut (A : Matching n) (k i : Fin (2*n)) :=
  if k=i then
    if A.pair i = prev i then finRotate (2*n) i else finRotate (2*n) (A.pair i)
  else k

variable [NeZero n]

def origin (n : ℕ) [NeZero n] : State n := (short n,0)

/-- Cuts between complete short pairs represent a single reference state. -/
def canon (A : Matching n) (k : Fin (2*n)) : State n :=
  if A = short n ∧ k.val % 2 = 0 then origin n else (A,k)

def step (p : State n) (i : Fin (2*n)) : State n :=
  canon (join p.1 i) (nextCut p.1 p.2 i)

inductive Reachable (n : ℕ) [NeZero n] : State n → Prop where
  | base : Reachable n (origin n)
  | advance {p} : Reachable n p → ∀ i, Reachable n (step p i)

instance decidableReachable (n : ℕ) [NeZero n] : DecidablePred (Reachable n) := Classical.decPred _

abbrev Live (n : ℕ) [NeZero n] := {p : State n // Reachable n p}

def root (n : ℕ) [NeZero n] : Live n := ⟨origin n,Reachable.base⟩

instance : Nonempty (Live n) := ⟨root n⟩

def move (p : Live n) (i : Fin (2*n)) : Live n := ⟨step p.1 i,p.2.advance i⟩

@[simp] theorem move_val (p : Live n) (i : Fin (2*n)) : (move p i).val = step p.val i := rfl

@[simp] theorem root_val (n : ℕ) [NeZero n] : (root n).val = origin n := rfl

@[simp] theorem canon_fst (A : Matching n) (k : Fin (2*n)) : (canon A k).1 = A := by
  unfold canon
  split
  · rename_i h
    exact h.1.symm
  rfl

@[simp] theorem step_fst (p : State n) (i : Fin (2*n)) :
    (step p i).1 = join p.1 i := canon_fst _ _

theorem live_induction (P : Live n → Prop) (h₀ : P (root n))
    (h : ∀ p, P p → ∀ i, P (move p i)) (p : Live n) : P p := by
  rcases p with ⟨p,hp⟩
  induction hp with
  | base => exact h₀
  | advance hp i ih => exact h ⟨_,hp⟩ ih i

end Quench.Bethe.Pairings
end
