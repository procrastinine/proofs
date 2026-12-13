module

public import Quench.Potts.Twist.Ring
public import Quench.Potts.Column

/-!
# Twisted endpoints of a matrix path

Closing the final state by a permutation gives the trace with its
permutation matrix inserted on the left of the mark. This convention is
used with physical colours in time and with auxiliary colours in space.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Twist

open Matrix

variable {X J C K : Type*} [Fintype X] [DecidableEq X] [CommSemiring K] {n : ℕ}

/-- On input a, the mark has weight f a and the output is h a. -/
def closure (h : Equiv.Perm X) (f : X → K) : Matrix X X K :=
  Matrix.of fun b a => if h a = b then f a else 0

theorem mul_closure (M : Matrix X X K) (h : Equiv.Perm X) (f : X → K) (b a : X) :
    (M * closure h f) b a = M b (h a) * f a := by
  simp [Matrix.mul_apply, closure, mul_ite]

theorem closure_trace (M : Matrix X X K) (h : Equiv.Perm X) (f : X → K) :
    trace (closure h f * M) = ∑ a, M a (h a) * f a := by
  rw [Matrix.trace_mul_comm, Matrix.trace]
  simp only [Matrix.diag_apply, mul_closure]

omit [Fintype X] [DecidableEq X] in
theorem advance_cons (h : Equiv.Perm X) (a : X) (p : Fin n → X) :
    (ring (n+1) h).advance (@Fin.cons n (fun _ => X) a p) =
      @Fin.snoc n (fun _ => X) p (h a) := by
  funext i
  induction i using Fin.lastCases with
  | last => rw [ring_last, Fin.cons_zero, Fin.snoc_last]
  | cast i => rw [ring_step, Fin.cons_succ, Fin.snoc_castSucc]

theorem closure_path [NeZero n] (M : Fin n → Matrix X X K) (h : Equiv.Perm X) (f : X → K) :
    trace (closure h f * ringProduct M) =
      ∑ x : Fin n → X, (∏ i, M i (x i) ((ring n h).advance x i)) * f (x 0) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    rw [closure_trace, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => X)),
      Fintype.sum_prod_type]
    simp only [ringProduct_apply, sum_mul, Fin.consEquiv_apply, advance_cons, Fin.cons_zero]

theorem closure_power [NeZero n] (M : Matrix X X K) (h : Equiv.Perm X) (f : X → K) :
    trace (closure h f * M^n) =
      ∑ x : Fin n → X, (∏ i, M (x i) ((ring n h).advance x i)) * f (x 0) := by
  rw [← ringProduct_const]
  exact closure_path _ _ _

/-- Simultaneous permutation of all physical colours in a row. -/
def global (J : Type*) (h : Equiv.Perm C) : Equiv.Perm (J → C) :=
  (Equiv.refl J).arrowCongr h

theorem global_apply (h : Equiv.Perm C) (x : J → C) (i : J) :
    global J h x i = h (x i) := rfl

variable [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

theorem global_closure (h : Equiv.Perm C) (f : (J → C) → ℝ) :
    closure (global J h) f = relabel J h * diagonal f := by
  ext b a
  rw [Matrix.mul_diagonal]
  simp only [closure, Matrix.of_apply, relabel, ite_mul, one_mul, zero_mul]
  rfl

theorem temporal [NeZero n] (M : Matrix (J → C) (J → C) ℝ)
    (h : Equiv.Perm C) (f : (J → C) → ℝ) :
    trace (relabel J h * diagonal f * M^n) =
      ∑ x : Fin n → J → C, (∏ i, M (x i) ((ring n (global J h)).advance x i)) * f (x 0) := by
  rw [← global_closure, closure_power]

omit [Fintype C] in
theorem relabel_one (C J : Type*) [DecidableEq C] [Fintype J] [DecidableEq J] :
    relabel J (1 : Equiv.Perm C) = 1 := by
  ext b a
  simp [relabel, Matrix.one_apply, eq_comm]

end Quench.Potts.Twist
