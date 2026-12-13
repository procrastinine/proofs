import Gacs.FixedRead
import Gacs.PartialRotation

/-!
# A Hamiltonian independent of the measurements during a pulse

On a fixed branch, a read projects onto values of the newly revealed
variables and updates the current letters on the read set. The old
values still label orthogonal coordinates. Once a coupling for all
snapshots is chosen, the same equation is used on every interval.
-/

noncomputable section
open Finset Real

namespace Gacs.Feedback.Snapshot

variable {I A H J : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    [Fintype H] [Fintype J] [DecidableEq J] [Nonempty J]

def Refines (s t : Snapshot I A) :=
  s.seen ⊆ t.seen ∧ ∀ i ∈ s.seen, s.old i = t.old i

/-- The input coordinate required by a branch is fixed on all read
sites. Sites still unread pass through unchanged. -/
def transfer (s t : Snapshot I A) (v : Copy I A → ℝ) (x : Copy I A) :=
  if t.accepts x.1 ∧ x.2 = t.live x.1 then v (x.1, s.live x.1) else 0

variable {s t : Snapshot I A}

omit [Fintype A] in
theorem move (h : s.Refines t) (a : (I → A) → ℝ) :
    transfer s t (s.vector a) = t.vector a := by
  funext x
  by_cases ht : t.accepts x.1
  · have hs : s.accepts x.1 := fun i hi => (ht i (h.1 hi)).trans (h.2 i hi).symm
    simp [transfer, vector, hs]
  · simp [transfer, vector, ht]

omit [Fintype A] in
theorem move_scalar (s t : Snapshot I A) (r : ℝ) (v : Copy I A → ℝ) :
    transfer s t (r • v) = r • transfer s t v := by
  funext x
  by_cases h : t.accepts x.1 ∧ x.2 = t.live x.1 <;> simp [transfer,h]

def state (a : Wave J (I → A)) (s : Snapshot I A) : Wave J (Copy I A) :=
  fun j => s.vector (a j)

omit [Fintype A] [DecidableEq J] [Nonempty J] in
theorem move_evolve (h : s.Refines t) (a : Wave J (I → A)) (g u : ℝ) (j : Option J) :
    transfer s t (evolve (state a s) g u j) = evolve (state a t) g u j := by
  cases j <;> simp only [evolve,state,move_scalar,move h]

/-- The family of possible snapshots is chosen before the time grid
and the actual outcomes. -/
theorem fixed (a : Wave J (I → A)) (r : H → Snapshot I A)
    (matchLaw : ∀ j i l,
      EqualLaw (a none) (a (some j)) ((r i).seen ∪ (r l).seen)) :
    ∃ c : J → Coupling (Copy I A), ∀ (g : ℝ) (u : ℕ → ℝ) (d : ℕ → H)
        (f : ℕ → ℝ → Wave J (Copy I A)) (n : ℕ),
      (∀ i < n, u i ≤ u (i+1)) → u 0 = 0 →
      (∀ i < n, (r (d i)).Refines (r (d (i+1)))) →
      f 0 (u 0) = (fun j => if j.isSome then 0 else state a (r (d 0)) none) →
      (∀ i < n, ∀ j, f (i+1) (u (i+1)) j =
        transfer (r (d i)) (r (d (i+1))) (f i (u (i+1)) j)) →
      (∀ i < n, ∀ v ∈ Set.Icc (u i) (u (i+1)),
        HasDerivAt (f i) (drive c g (f i v)) v) →
      f n (u n) = evolve (state a (r (d n))) g (u n) := by
  choose c hc using fun j => common (a none) (a (some j)) r (matchLaw j)
  refine ⟨c,?_⟩
  intro g u d f n ht hz hr hi he hd
  have step (k : ℕ) (hk : k ≤ n) :
      f k (u k) = evolve (state a (r (d k))) g (u k) := by
    induction k with
    | zero => rw [hi,hz,start]
    | succ k ih =>
      have hlt : k < n := hk
      have hv := continuation c (state a (r (d k))) (fun j => (hc j (d k)).1)
        (fun j => (hc j (d k)).2) g _ _ (ht k hlt) (f k)
        (ih (Nat.le_of_lt hlt)) (hd k hlt)
      funext j
      rw [he k hlt, hv]
      exact move_evolve (hr k hlt) a g _ j
  exact step n le_rfl

end Gacs.Feedback.Snapshot
