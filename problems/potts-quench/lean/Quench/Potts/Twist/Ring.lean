module

public import Quench.Potts.Twist.Shift
public import Quench.FK.Involution

/-!
# One seam and its order around the ring

We put the seam on the bond from the last site to zero. Going around
the ring once acts by a simultaneous colour permutation. When that
permutation is an involution the period divides twice the ring size.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Twist

open Matrix

variable {C : Type*} {n : ℕ}

/-- The edge from n−1 to zero, also for the one-site ring. -/
def wrap (i : Fin n) : Bool := decide (i.val + 1 = n)

def ring (n : ℕ) (g : Equiv.Perm C) : Twist (Fin n) C :=
  ⟨finRotate n, fun i => if wrap i then g else 1⟩

@[simp] theorem ring_one (C : Type*) (n : ℕ) :
    ring n (1 : Equiv.Perm C) = plain C (finRotate n) := by
  simp [ring, plain]

variable (g : Equiv.Perm C)

theorem ring_step (a : Fin (n+1) → C) (i : Fin n) :
    (ring (n+1) g).advance a i.castSucc = a i.succ := by
  change (if wrap i.castSucc then g else (1 : Equiv.Perm C)) (a (finRotate _ i.castSucc)) = _
  rw [show finRotate _ i.castSucc = i.succ from finRotate_of_lt i.isLt]
  simp [wrap, i.isLt.ne]

theorem ring_last (a : Fin (n+1) → C) :
    (ring (n+1) g).advance a (Fin.last n) = g (a 0) := by
  change (if wrap (Fin.last n) then g else (1 : Equiv.Perm C)) (a (finRotate _ (Fin.last n))) = _
  simp [wrap]

theorem ring_site (i : Fin (n+1)) (a : Fin (n+1) → C) :
    ((ring (n+1) g).advance^i.val) a 0 = a i := by
  induction i using Fin.induction generalizing a with
  | zero => simp
  | succ i ih =>
    rw [Fin.val_succ, pow_succ, Equiv.Perm.mul_apply]
    exact (ih _).trans (ring_step _ _ i)

theorem ring_round_zero (a : Fin (n+1) → C) :
    ((ring (n+1) g).advance^(n+1)) a 0 = g (a 0) := by
  rw [pow_succ, Equiv.Perm.mul_apply]
  exact (ring_site g (Fin.last n) _).trans (ring_last g a)

theorem ring_round (a : Fin n → C) : ((ring n g).advance^n) a = g ∘ a := by
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ n =>
    funext i
    rw [← ring_site g i (((ring (n+1) g).advance^(n+1)) a), ← Equiv.Perm.mul_apply, ← pow_add,
      Nat.add_comm i.val (n+1), pow_add,
      Equiv.Perm.mul_apply, ring_round_zero, ring_site]
    rfl

theorem ring_period (s : FK.Seam C) (n : ℕ) : (ring n s.g).advance^(2*n) = 1 := by
  ext a i
  rw [two_mul, pow_add, Equiv.Perm.mul_apply, ring_round, ring_round,
    Function.comp_apply, Function.comp_apply, s.twice, Equiv.Perm.one_apply]

variable [Fintype C] [DecidableEq C]

theorem ring_power (n : ℕ) : (ring n g).physical^n = relabel (Fin n) g := by
  ext b a
  rw [shift_power, ring_round]
  rfl

theorem ring_double (s : FK.Seam C) (n : ℕ) : (ring n s.g).physical^(2*n) = 1 := by
  ext b a
  rw [shift_power, ring_period, Equiv.Perm.one_apply, Matrix.one_apply]
  simp only [eq_comm]

end Quench.Potts.Twist
