module

public import Quench.Potts.Twist.Cell

/-!
# Exact exchange of the periods of a marked torus

Transposing the even sublattice interchanges the two commuting colour
permutations. The intermediate spins have already been summed. At the
corner where both seams meet, commutation is exactly the condition
that identifies the two readings of the opposite corner.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Twist

open Matrix

variable {J I C K : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Fintype C] [DecidableEq C] [CommSemiring K]

def transposeArray (I J C : Type*) : (I → J → C) ≃ (J → I → C) where
  toFun x j i := x i j
  invFun x i j := x j i
  left_inv _ := rfl
  right_inv _ := rfl

/-- An array with one permutation on each bond of either axis. -/
def weight (D : Twist J C) (U : Twist I C) (a d : K) (x : I → J → C) :=
  ∏ i, ∏ j, cell a d (x i j) (D.link j (x i (D.next j))) (U.link i (x (U.next i) j))
    (D.link j (U.link i (x (U.next i) (D.next j))))

omit [DecidableEq I] [DecidableEq J] in
theorem exchange_weight (D : Twist J C) (U : Twist I C)
    (h : ∀ i j, Commute (D.link j) (U.link i)) (a d : K) (x : I → J → C) :
    weight D U a d x = weight U D a d (transposeArray I J C x) := by
  unfold weight
  rw [prod_comm]
  refine prod_congr rfl fun j _ => prod_congr rfl fun i _ => ?_
  rw [cell_swap, ← Equiv.Perm.mul_apply, (h i j).eq, Equiv.Perm.mul_apply]
  rfl

variable {n m : ℕ} [NeZero m] [NeZero n]

theorem array_trace (D : Twist J C) (h : Equiv.Perm C) (a d : K) (f : (J → C) → K) :
    trace (closure (global J h) f * D.square a d ^ m) =
      ∑ x : Fin m → J → C, weight D (ring m h) a d x * f (x 0) := by
  rw [closure_power]
  refine sum_congr rfl fun x _ => congrArg (· * f (x 0)) ?_
  simp only [weight, square_apply, advance_apply (D := D)]
  refine prod_congr rfl fun i _ => ?_
  have he (j : J) : (ring m (global J h)).advance x i j =
      (ring m h).link i (x ((ring m h).next i) j) := by
    by_cases hi : wrap i
    · simp [ring, advance_apply, global_apply, hi]
    simp [ring, advance_apply, hi]
  simp only [he]

omit [Fintype C] [DecidableEq C] [NeZero m] [NeZero n] in
theorem link_commute {g h : Equiv.Perm C} (hc : Commute g h) (i : Fin m) (j : Fin n) :
    Commute ((ring n g).link j) ((ring m h).link i) := by
  simp only [ring]
  split_ifs
  · exact hc
  · exact Commute.one_right _
  · exact Commute.one_left _
  exact Commute.refl _

/-- The exact exchange identity. In particular a temporal seam becomes
a spatial seam. The single mark can be any colour function. -/
theorem exchange_periods (n m : ℕ) [NeZero n] [NeZero m] {g h : Equiv.Perm C}
    (hc : Commute g h) (a d : K) (f : C → K) :
    trace (closure (global (Fin n) h) (fun x => f (x 0)) * (ring n g).square a d ^ m) =
      trace (closure (global (Fin m) g) (fun x => f (x 0)) * (ring m h).square a d ^ n) := by
  rw [array_trace, array_trace]
  exact Fintype.sum_equiv (transposeArray (Fin m) (Fin n) C) _ _
    (fun x => congrArg (· * f (x 0 0)) (exchange_weight _ _ (link_commute hc) a d x))

/-- The bulk normalization contributes the same scalar in both readings. -/
theorem exchange_scaled (n m : ℕ) [NeZero n] [NeZero m] {g h : Equiv.Perm C}
    (hc : Commute g h) (a d e : K) (f : C → K) :
    trace (closure (global (Fin n) h) (fun x => f (x 0)) *
      ((e^n)^2 • (ring n g).square a d) ^ m) =
    trace (closure (global (Fin m) g) (fun x => f (x 0)) *
      ((e^m)^2 • (ring m h).square a d) ^ n) := by
  rw [smul_pow, smul_pow, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_smul, exchange_periods n m hc, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
    show n * (2 * m) = m * (2 * n) by ring]

theorem exchange_physical (n m : ℕ) [NeZero n] [NeZero m] (h : Equiv.Perm C)
    (r : ℝ) (f : C → ℝ) :
    trace (relabel (Fin n) h * diagonal (fun x => f (x 0)) *
      (shift (finRotate n) * (Potts.T (C := C) (finRotate n) r)^2)^m) =
    trace (diagonal (fun x => f (x 0)) *
      ((ring m h).physicalᵀ * (ring m h).T r ^ 2)^n) := by
  have he := exchange_periods n m (Commute.one_left h) 1 r f
  rw [global_closure, global_closure, relabel_one, one_mul, ring_one, square_real, square_real,
    plain_physical_transpose, plain_T] at he
  exact he

end Quench.Potts.Twist
