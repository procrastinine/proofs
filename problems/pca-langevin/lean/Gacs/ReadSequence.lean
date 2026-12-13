import Gacs.PartialRotation

/-!
# The joint outcome law after an arbitrary list of reads

An original value is retained even after its spin is overwritten. At a cut
the result of all reads so far is a function of these original values.
Each new result refines the preceding partition. Individual branches below
are left unnormalized, so that the last sum is a sum of Born probabilities.
-/

noncomputable section
open Finset Real

namespace Gacs.Feedback

variable {J X D : Type*} [Fintype J] [Fintype X] [DecidableEq J] [Nonempty J]
    [DecidableEq D]

def part (r : X → D) (d : D) (a : Wave J X) : Wave J X :=
  restrictRead r (fun y => if y = d then 1 else 0) a

omit [Fintype J] [Fintype X] [DecidableEq J] [Nonempty J] in
theorem narrow {r s : X → D} {d e : D} (a : Wave J X)
    (h : ∀ x, s x = e → r x = d) :
    part s e (part r d a) = part s e a := by
  funext j x
  by_cases he : s x = e
  · simp [part, restrictRead, he, h x he]
  · simp [part, restrictRead, he]

omit [Fintype J] [DecidableEq J] [Nonempty J] in
theorem part_mass (r : X → D) (d : D) (a : Wave J X) (i : Option J) :
    mass (part r d a i) = Coupling.prob r (a i) d := by
  unfold mass Coupling.prob Coupling.block
  rw [sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases h : r x = d <;> simp [part, restrictRead, h]

/-- A cut indexed by `i` uses Hamiltonian `c i` until the next read.
The path `d` specifies a single outcome history in the successive partitions. -/
theorem branch (a : Wave J X) (h : ℝ) (t : ℕ → ℝ) (r : ℕ → X → D)
    (c : ℕ → J → Coupling X) (d : ℕ → D) (f : ℕ → ℝ → Wave J X)
    (n : ℕ) (ht : ∀ i < n, t i ≤ t (i+1))
    (ht₀ : t 0 = 0) (empty : ∀ x, r 0 x = d 0)
    (step : ∀ i < n, ∀ x, r (i+1) x = d (i+1) → r i x = d i)
    (tr : ∀ i < n, ∀ j, (c i j).Tracks (r i) (a none) (a (some j)))
    (init : f 0 (t 0) = fun i => if i.isSome then 0 else a none)
    (read : ∀ i < n, f (i+1) (t (i+1)) = part (r (i+1)) (d (i+1)) (f i (t (i+1))))
    (eqn : ∀ i < n, ∀ u ∈ Set.Icc (t i) (t (i+1)),
      HasDerivAt (f i) (drive (c i) h (f i u)) u) :
    f n (t n) = part (r n) (d n) (evolve a h (t n)) := by
  have aux (k : ℕ) (hk : k ≤ n) :
      f k (t k) = part (r k) (d k) (evolve a h (t k)) := by
    induction k with
    | zero =>
      rw [init, ht₀, start]
      funext i x
      simp [part, restrictRead, empty]
    | succ k ih =>
      have hk' : k < n := hk
      have hi := ih (Nat.le_of_lt hk')
      unfold part at hi
      rw [restrict_evolve] at hi
      let w := fun y => if y = d k then (1:ℝ) else 0
      have hsol := continuation (c k) (restrictRead (r k) w a)
        (fun j => (tr k hk' j w).1) (fun j => (tr k hk' j w).2)
        h _ _ (ht k hk') (f k) hi (eqn k hk')
      rw [read k hk', hsol, ← restrict_evolve]
      exact narrow _ (step k hk')
  exact aux n le_rfl

omit [DecidableEq J] in
theorem branch_probability (r : X → D) (d : D) (a : Wave J X) (h t : ℝ)
    (hm : ∀ j, Coupling.prob r (a (some j)) d = Coupling.prob r (a none) d) :
    (∑ j, mass (part r d (evolve a h t) (some j))) =
      sin (speed J * h * t) ^ 2 * Coupling.prob r (a none) d := by
  unfold part
  rw [restrict_evolve]
  apply active_probability
  intro j
  exact (part_mass r d a (some j)).trans (hm j)

omit [DecidableEq J] in
theorem total_probability [Fintype D] (r : X → D) (a : Wave J X) (h t : ℝ)
    (hm : ∀ j, Coupling.prob r (a (some j)) = Coupling.prob r (a none))
    (hn : mass (a none) = 1) :
    (∑ d, ∑ j, mass (part r d (evolve a h t) (some j))) = sin (speed J * h * t) ^ 2 := by
  have hf : ∑ d, Coupling.prob r (a none) d = 1 :=
    (sum_fiberwise univ r fun x => a none x ^ 2).trans hn
  calc
    _ = ∑ d, sin (speed J * h * t) ^ 2 * Coupling.prob r (a none) d :=
      sum_congr rfl fun d _ => branch_probability r d a h t (fun j => congrFun (hm j) d)
    _ = _ := by rw [← mul_sum, hf, mul_one]

omit [DecidableEq J] [Nonempty J] in
/-- Keeping all original variables allows any test of the final label
and the original string, including the values in overwritten spins. -/
theorem tested [Fintype D] (r : X → D) (a : Wave J X) (h t : ℝ)
    (ok : J → X → ℝ) :
    (∑ d, ∑ j, ∑ x, ok j x * part r d (evolve a h t) (some j) x ^ 2) =
      (sin (speed J * h * t) / speed J) ^ 2 *
        ∑ j, ∑ x, ok j x * a (some j) x ^ 2 := by
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro x _
  rw [sum_eq_single (r x)]
  · simp [part, restrictRead, evolve]
    ring
  · intro d _ hd
    simp [part, restrictRead, Ne.symm hd]
  · simp

end Gacs.Feedback
