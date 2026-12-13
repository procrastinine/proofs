module

public import Quench.Potts.Twist.Exchange

/-!
# Exchanging periods with two spin marks

The first mark is at the origin. A second mark in time row i and
spatial column j appears in time row j and spatial column i after
transposition. The formula also allows coincident points and any
commuting pair of colour seams.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Twist

open Matrix

variable {X C K : Type*} [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C]
  [CommSemiring K] {n m : ℕ}

theorem marked_product {A : Type*} [Monoid A] (i : Fin n) (M G : A) :
    ringProduct (fun j => if i = j then G * M else M) =
      M ^ i.val * G * M ^ (n-i.val) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    induction i using Fin.cases with
    | zero =>
      rw [ringProduct_succ]
      simp only [ite_true, Ne.symm (Fin.succ_ne_zero _), ite_false,
        ringProduct_const, Fin.val_zero, Nat.sub_zero, pow_zero, one_mul, pow_succ', mul_assoc]
    | succ i =>
      rw [ringProduct_succ]
      simp only [Fin.succ_ne_zero, ite_false, Fin.succ_inj, ih, Fin.val_succ,
        Nat.succ_sub_succ_eq_sub, pow_succ', mul_assoc]

theorem closure_two [NeZero n] (M : Matrix X X K) (h : Equiv.Perm X) (f g : X → K)
    (i : Fin n) :
    trace (closure h f * M^i.val * diagonal g * M^(n-i.val)) =
      ∑ x : Fin n → X,
        (∏ j, M (x j) ((ring n h).advance x j)) * f (x 0) * g (x i) := by
  rw [mul_assoc (closure _ _), mul_assoc (closure _ _), ← marked_product i, closure_path]
  refine sum_congr rfl fun x _ => ?_
  have he (j : Fin n) :
      (if i = j then diagonal g * M else M) (x j) ((ring n h).advance x j) =
        (if i = j then g (x j) else 1) * M (x j) ((ring n h).advance x j) := by
    split
    · rw [Matrix.diagonal_mul]
    rw [one_mul]
  simp only [he, prod_mul_distrib, prod_ite_eq, mem_univ, ite_true]
  ac_rfl

def site (i : Fin n) (f : C → K) : Matrix (Fin n → C) (Fin n → C) K :=
  diagonal (fun a => f (a i))

theorem array_two [NeZero n] [NeZero m]
    (D : Twist (Fin n) C) (h : Equiv.Perm C) (a d : K) (f g : C → K) (i : Fin m) (j : Fin n) :
    trace (closure (global (Fin n) h) (fun x => f (x 0)) *
      D.square a d ^ i.val * site j g * D.square a d ^ (m-i.val)) =
      ∑ x : Fin m → Fin n → C, weight D (ring m h) a d x * f (x 0 0) * g (x i j) := by
  rw [site, closure_two]
  refine sum_congr rfl fun x _ => congrArg (fun z => z * f (x 0 0) * g (x i j)) ?_
  simp only [weight, square_apply, advance_apply (D := D)]
  refine prod_congr rfl fun k _ => ?_
  have he (j : Fin n) : (ring m (global (Fin n) h)).advance x k j =
      (ring m h).link k (x ((ring m h).next k) j) := by
    by_cases hk : wrap k
    · simp [ring, advance_apply, global_apply, hk]
    simp [ring, advance_apply, hk]
  simp only [he]

theorem exchange_two [NeZero n] [NeZero m] {u v : Equiv.Perm C}
    (hc : Commute u v) (a d : K) (f g : C → K) (i : Fin m) (j : Fin n) :
    trace (closure (global (Fin n) v) (fun x => f (x 0)) *
      (ring n u).square a d ^ i.val * site j g * (ring n u).square a d ^ (m-i.val)) =
    trace (closure (global (Fin m) u) (fun x => f (x 0)) *
      (ring m v).square a d ^ j.val * site i g * (ring m v).square a d ^ (n-j.val)) := by
  rw [array_two, array_two]
  exact Fintype.sum_equiv (transposeArray (Fin m) (Fin n) C) _ _
    (fun x => congrArg (fun z => z * f (x 0 0) * g (x i j))
      (exchange_weight _ _ (link_commute hc) a d x))

omit [Fintype C] in
theorem closure_site [NeZero n] (f : C → K) :
    closure (global (Fin n) (1 : Equiv.Perm C)) (fun x => f (x 0)) = site (n := n) 0 f := by
  ext b a
  change (if a = b then f (a 0) else 0) = diagonal (fun x : Fin n → C => f (x 0)) b a
  by_cases h : a = b
  · subst a; simp
  simp [h, Ne.symm h]

end Quench.Potts.Twist
