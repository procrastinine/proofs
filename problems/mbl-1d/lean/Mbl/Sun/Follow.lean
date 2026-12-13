module

public import Mbl.Sun.Inheritance

/-!
# Restarting at every later site on the same field sample

Tracking a different spin changes the observable and its running
maximum. The Hamiltonian and the probability measure stay fixed.
A single sample can therefore be used for all the memory estimates.
-/

@[expose] public section

noncomputable section

namespace Mbl.Sun.Sequence.Chain

open Matrix MeasureTheory Mbl.Memory Filter
open scoped Matrix.Norms.L2Operator Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (C : Chain ι)

/-- Follow the spin inserted immediately after step k. For the first
k+1 steps this history agrees with the original process. -/
def follow (k n : ℕ) : History (Sample n) (States ι n) :=
  Nat.rec (motive := fun i => History (Sample i) (States ι i)) (C.run 0)
    (fun i F => if i = k then F.restart (C.measurable i) (C.reversing i)
      else F.append (C.measurable i) (C.reversing i)) n

theorem follow_new (k : ℕ) : C.follow k (k+1) =
    (C.follow k k).restart (C.measurable k) (C.reversing k) := by
  simp [follow]
  rfl

theorem follow_step {k n : ℕ} (h : n ≠ k) : C.follow k (n+1) =
    (C.follow k n).append (C.measurable n) (C.reversing n) := by
  simp [follow, h]
  rfl

theorem follow_H (k n : ℕ) : (C.follow k n).H = (C.run n).H := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases h : n = k
    · subst n
      rw [C.follow_new]
      change (fun x : Sample k × ℝ => grow ((C.follow k k).H x.1) (C.W k x.1) x.2) = _
      rw [ih]
      rfl
    · rw [C.follow_step h]
      change (fun x : Sample n × ℝ => grow ((C.follow k n).H x.1) (C.W n x.1) x.2) = _
      rw [ih]
      rfl

theorem follow_Z_new (k : ℕ) : (C.follow k (k+1)).Z = spin (States ι k) := by
  rw [C.follow_new]
  rfl

theorem follow_Z_old {k n : ℕ} (h : k < n) :
    (C.follow k (n+1)).Z = extend (C.follow k n).Z := by
  rw [C.follow_step h.ne']
  rfl

variable {ν : ℕ → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)] {B : ℕ → ℝ} {N ρ : ℝ}

theorem follow_path (hN : (Fintype.card ι : ℝ) ≤ N)
    (hν : ∀ j, BoundedDensity (ν j) ρ) (hb : C.Moments ν B) (k n : ℕ) :
    Path (N * 2^(k+1)) ρ (fun j => B (k+1+j)) n (law ν (k+1+n))
      (C.follow k (k+1+n)) := by
  induction n with
  | zero =>
    rw [Nat.add_zero, C.follow_new]
    exact Path.restart (μ := law ν k) (ν := ν (k+1)) _ (C.measurable k)
      (C.reversing k) (hν _) (C.path hN hν hb k).dimension (hb.finite k) (hb.mean k)
  | succ n ih =>
    rw [show k+1+n.succ = (k+1+n)+1 by rfl, C.follow_step (show k+1+n ≠ k by omega)]
    exact ih.more (ν := ν (k+1+n+1)) (C.measurable _) (C.reversing _) (hν _)
      (hb.finite _) (hb.mean _)

theorem geometric_path {b : ℕ} {α G : ℝ} (hN : (Fintype.card ι : ℝ) ≤ 2^b)
    (hν : ∀ j, BoundedDensity (ν j) ρ)
    (hb : C.Moments ν (fun j => G * (α^(b+(j+1)))^2)) (k n : ℕ) :
    Path (2^(b+(k+1))) ρ (fun j => G * (α^(b+(k+1)+(j+1)))^2) n
      (law ν (k+1+n)) (C.follow k (k+1+n)) := by
  rw [pow_add]
  simpa only [Nat.add_assoc] using C.follow_path hN hν hb k n

end Mbl.Sun.Sequence.Chain
